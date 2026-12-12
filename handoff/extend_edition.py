#!/usr/bin/env python3
"""Extend an audited source edition with whole-file-checked source candidates."""
import argparse
from collections import defaultdict
import gzip
from hashlib import md5, sha256
from io import BytesIO
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from zipfile import ZIP_DEFLATED, ZipFile

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'miz3'))
from audit_edition import audit
from build_miz3_sources import same_sequent_up_to_invented_types
from index_proof_typing import index as typing_index
from index_remaining_files import evidence_rows, selector_file
from miz3_proof_provenance import HISTORY_MEMBER as PROVENANCE_HISTORY
from miz3_typing_stats import HISTORY_MEMBER
from package_hol_miz3_corpus import pack
from release_miz3_sources import CHECKER_RUNTIME, RUNTIME, collect_typing_stats, release
from restore_source_receipts import REFERENCE, restore
from verify_miz3_sources import checked_window_selectors, returned_source_files


SOURCE = 'hol-light-miz3-source-release.zip'
CORPUS = 'hol-light-miz3-checked-corpus.zip'


def correspondence(data):
    by_file = defaultdict(list)
    for line in data.splitlines():
        row = json.loads(line)
        by_file[row['file']].append(row)
    return by_file


def proof_keys(rows):
    return {row['selector'] for row in rows}


def read_sequents(data):
    with ZipFile(BytesIO(data)) as archive:
        return {name: archive.read(name) for name in archive.namelist()}


def store_file(tree, file, data):
    destination = tree / file
    destination.parent.mkdir(parents=True, exist_ok=True)
    destination.write_bytes(data)


def verified_importer(state, stock, reference, pin, previous_commit=None):
    if state is None:
        return None
    requested = os.environ.get('MIZ3_PUBLICATION_RUNTIME')
    pointer = state / 'verified-release-importer.json'
    latest_commit = json.loads(pointer.read_text())['importer_commit'] if pointer.is_file() else None
    requested_commit = None
    if requested:
        requested_commit = subprocess.check_output(
            ['git', '-C', str(Path(__file__).resolve().parents[1]), 'rev-parse', '--verify',
             '--end-of-options', requested + '^{commit}'], text=True).strip()
    preferred = (requested_commit, latest_commit, previous_commit) if requested else (previous_commit, latest_commit)
    commits = list(dict.fromkeys(filter(None, preferred)))
    snapshots = []
    for commit in commits:
        if not re.fullmatch('[a-f0-9]{40}', commit):
            raise ValueError('Invalid verified importer revision')
        snapshots.append(state / 'release-importer-attestations' / commit)
    if not requested:
        snapshots.append(state / 'verified-release-importer')
    for snapshot in snapshots:
        metadata = snapshot / 'receipt.json'
        if not metadata.is_file():
            continue
        runtime = snapshot / 'miz3'
        if all((runtime / module).read_bytes() == (stock / 'miz3' / module).read_bytes() for module in CHECKER_RUNTIME):
            break
    else:
        if requested:
            raise ValueError('No verified importer matches the packaged runtime sources')
        return None
    data = json.loads(metadata.read_text())
    transcript = (snapshot / 'full.log').read_bytes()
    if (data['source_commit'] != pin or data['native_import_regression'] != 'passed' or
            data['transcript_sha256'] != sha256(transcript).hexdigest() or
            b'Miz3 HOL import regression passed' not in transcript.splitlines()):
        raise ValueError('The verified importer receipt does not match the regression transcript')
    files = {module: sha256((runtime / module).read_bytes()).hexdigest() for module in RUNTIME}
    if any(data['files'].get(module) != digest for module, digest in files.items()):
        raise ValueError('The verified importer sources differ from the regression snapshot')
    (reference / 'importer-runtime.json').write_text(json.dumps(dict(data, files=files), indent=2, sort_keys=True) + '\n')
    (reference / 'importer-regression.log.gz').write_bytes(gzip.compress(transcript, mtime=0))
    return runtime


def prerequisite_bindings(path):
    bindings = {}
    for line in path.read_text().splitlines():
        if not line:
            continue
        selector, *dependencies = line.split('\t')
        if not selector or any(not dependency for dependency in dependencies) or selector in bindings:
            raise ValueError(f'Invalid prerequisite binding in {path}: {selector}')
        if dependencies:
            bindings[selector] = dependencies
    return bindings


def write_prerequisite_bindings(path, bindings):
    path.write_text(''.join('\t'.join([selector, *dependencies]) + '\n'
                            for selector, dependencies in bindings.items()))


def update_prerequisites(reference, generated, selectors):
    old = reference / 'prerequisites'
    new = generated / 'miz3-reference' / 'prerequisites'
    by_binding = old / 'by-binding.tsv'
    table = {selector: dependencies for selector, dependencies in prerequisite_bindings(by_binding).items()
             if selector not in selectors}
    needed = set()
    for selector, dependencies in prerequisite_bindings(new / 'by-binding.tsv').items():
        if selector in selectors:
            table[selector] = dependencies
            needed.update(dependencies)
    order_file = old / 'order.txt'
    order = dict.fromkeys(order_file.read_text().splitlines())
    for selector in (new / 'order.txt').read_text().splitlines():
        if selector not in needed:
            continue
        stem = md5(selector.encode()).hexdigest()
        for path in new.glob(stem + '.*'):
            target = old / path.name
            if target.is_file() and path.suffix == '.sequent' and target.read_bytes() != path.read_bytes():
                raise ValueError(f'Original prerequisite sequent differs at {selector}')
            if selector not in order:
                shutil.copyfile(path, target)
        order[selector] = None
    if not needed <= order.keys():
        raise ValueError('Update omits an archived core prerequisite')
    write_prerequisite_bindings(by_binding, table)
    order_file.write_text(''.join(selector + '\n' for selector in order))


def archive_typing_history(archive, pin):
    def read(file):
        return archive.read('hol-light/' + file)

    if read('miz3-reference/revision.txt') != pin:
        raise ValueError(f'Typing baseline has a different original revision: {archive.filename}')
    if REFERENCE + HISTORY_MEMBER in archive.NameToInfo:
        return archive.read(REFERENCE + HISTORY_MEMBER).decode()
    groups, files = typing_index(read)
    return collect_typing_stats(read, groups, files).history()


def index_additional_checked_proofs(corpus, reference, placed):
    """Account for checked proofs in a supplied archive outside the updated source files."""
    path = reference / 'unplaced.tsv'
    reasons = dict(line.split('\t', 1) for line in path.read_text().splitlines())
    with ZipFile(corpus) as archive:
        checked = {line.split('\t', 1)[0] for line in archive.read('proof-index.tsv').decode().splitlines()[1:]}
        native = {line.split('\t', 1)[0] for line in archive.read('upstream-miz3.tsv').decode().splitlines()[1:]}
    additional = checked - placed - reasons.keys()
    for selector in sorted(additional):
        reasons[selector] = ('original native Miz3 quotation retained' if selector in native else
                             'independently checked proof outside this source update')
    for selector in native & reasons.keys():
        if reasons[selector] == 'independently checked proof outside this source update':
            reasons[selector] = 'original native Miz3 quotation retained'
    path.write_text(''.join(f'{selector}\t{reason}\n' for selector, reason in reasons.items()))


def extend(stock, previous, output, updates, native_inputs, spans, proof_calls, state=None, typing_baselines=(),
           window_updates=(), reuse_checked_corpus=False, evidence_spans=()):
    if reuse_checked_corpus and native_inputs:
        raise ValueError('Reusing the checked corpus requires an update without new native inputs')
    output.mkdir(parents=True, exist_ok=False)
    receipts = output / 'checks'
    receipts.mkdir()
    tree = output / 'tree'
    reference = tree / 'miz3-reference'
    reference.mkdir(parents=True)
    updates_by_file = {}
    candidates = {}
    checks = {}
    window_files = {file for file, _, _ in window_updates}
    updates = [*updates, *window_updates]
    changed = {file for file, _, _ in updates}

    def retain_receipt(receipt):
        names = ('verification.json', 'embedded.tsv', 'returned-files.tsv', 'runtime.tsv', 'verified.ok')
        files = {name: (receipt / name).read_bytes() for name in names if (receipt / name).is_file()}
        destination = receipts / f'extension-{receipt.parent.name}-{receipt.name}'
        if destination.exists():
            if {path.name: path.read_bytes() for path in destination.iterdir()} == files:
                return
            manifest = {name: sha256(data).hexdigest() for name, data in files.items()}
            digest = sha256(json.dumps(manifest, sort_keys=True).encode()).hexdigest()[:16]
            destination = destination.with_name(f'{destination.name}-{digest}')
            if destination.exists() and {path.name: path.read_bytes() for path in destination.iterdir()} == files:
                return
        destination.mkdir()
        for name, data in files.items():
            (destination / name).write_bytes(data)

    with ZipFile(previous / SOURCE) as published:
        runtime_receipt = REFERENCE + 'importer-runtime.json'
        previous_importer = (json.loads(published.read(runtime_receipt))['importer_commit']
                             if runtime_receipt in published.NameToInfo else None)
        restore(published, receipts)
        for spec in receipts.glob('*/verification.json'):
            window = json.loads(spec.read_text()).get('source_window')
            if window and window['file'] in changed:
                shutil.rmtree(spec.parent)
        old = correspondence(published.read(REFERENCE + 'correspondence.jsonl'))
        original_sequents = read_sequents(published.read(REFERENCE + 'original-sequents.zip'))
        pin = published.read(REFERENCE + 'revision.txt')
        history = []
        provenance_history = []
        for path in typing_baselines:
            with ZipFile(path) as baseline:
                history.append(archive_typing_history(baseline, pin))
                if REFERENCE + PROVENANCE_HISTORY in baseline.NameToInfo:
                    provenance_history.append(baseline.read(REFERENCE + PROVENANCE_HISTORY).decode())
        history.append(archive_typing_history(published, pin))
        if REFERENCE + PROVENANCE_HISTORY in published.NameToInfo:
            provenance_history.append(published.read(REFERENCE + PROVENANCE_HISTORY).decode())
        for member in published.namelist():
            if member.startswith((REFERENCE + 'prerequisites/', REFERENCE + 'migration-evidence/')):
                store_file(tree, member.removeprefix('hol-light/'), published.read(member))
        by_binding = reference / 'prerequisites' / 'by-binding.tsv'
        if by_binding.is_file():
            write_prerequisite_bindings(by_binding, prerequisite_bindings(by_binding))
        if state is not None:
            for path in sorted((state / 'migration-evidence').glob('*-runtime-generator.json')):
                relative = 'miz3-reference/migration-evidence/' + path.name
                data = path.read_bytes()
                existing = tree / relative
                if existing.is_file() and existing.read_bytes() != data:
                    raise ValueError(f'Checkpoint changes published generator evidence in {relative}')
                store_file(tree, relative, data)
            evidence = state / 'migration-evidence'
            replays = [evidence / 'richter-interactive-source-replay.zip',
                       evidence / 'jordan-original-inline-rejections.zip',
                       *sorted(evidence.glob('*-original-load-limit.zip'))]
            for replay in replays:
                if replay.is_file():
                    store_file(tree, 'miz3-reference/migration-evidence/' + replay.name, replay.read_bytes())
        (reference / 'revision.txt').write_bytes(pin)
        for file, generated, receipt in updates:
            if file in updates_by_file or file.startswith('/') or '..' in Path(file).parts:
                raise ValueError(f'Invalid or repeated source update: {file}')
            generated, receipt = generated.resolve(), receipt.resolve()
            index = generated / 'miz3-reference'
            if generated not in candidates:
                if (index / 'revision.txt').read_bytes() != pin:
                    raise ValueError(f'Original revision differs in {generated}')
                candidates[generated] = (correspondence((index / 'correspondence.jsonl').read_bytes()),
                                         read_sequents((index / 'original-sequents.zip').read_bytes()))
            if file not in window_files and receipt not in checks:
                spec = json.loads((receipt / 'verification.json').read_text())
                if spec['source_commit'] != pin.decode().strip():
                    raise ValueError(f'Original revision differs in {receipt}')
                returned = dict(line.split('\t', 1) for line in (receipt / 'returned-files.tsv').read_text().splitlines())
                checked = dict(line.split('\t', 1) for line in (receipt / 'embedded.tsv').read_text().splitlines())
                retain_receipt(receipt)
                checks[receipt] = spec, returned, checked
            index_rows, sequents = candidates[generated]
            rows = index_rows.get(file, ())
            selectors = proof_keys(rows)
            earlier = {row['selector']: row for row in old.get(file, ())}
            if not rows or len(selectors) != len(rows) or not earlier.keys() <= selectors:
                raise ValueError(f'Update drops an existing checked source position in {file}')
            data = (generated / file).read_bytes()
            if file in window_files:
                original = subprocess.check_output(['git', 'show', pin.decode().strip() + ':' + file], cwd=stock)
                covered = set()
                for spec_file in sorted(receipt.rglob('verification.json')):
                    spec = json.loads(spec_file.read_text())
                    run = spec_file.parent
                    if spec.get('source_window', {}).get('file') != file or not (run/'verified.ok').is_file():
                        continue
                    if spec['source_commit'] != pin.decode().strip() or file not in returned_source_files(run, spec['files']):
                        raise ValueError(f'No byte-exact original-context window return in {run}')
                    checked = dict(line.split('\t', 1) for line in (run/'embedded.tsv').read_text().splitlines())
                    covered.update(checked_window_selectors(spec, original, data, rows, checked))
                    retain_receipt(run)
                if covered != selectors:
                    raise ValueError(f'Missing rewritten source window proof check in {file}')
            else:
                spec, returned, checked = checks[receipt]
                if returned.get(file) != sha256(data).hexdigest() or returned[file] != spec['files'].get(file):
                    raise ValueError(f'No byte-exact original-context return for {file}')
                if any(checked.get(selector) != 'checked' for selector in selectors):
                    raise ValueError(f'Missing rewritten source proof check in {file}')
            for row in rows:
                selector = row['selector']
                member = md5(selector.encode()).hexdigest() + '.sequent'
                current = sequents[member]
                if selector in earlier:
                    previous_sequent = original_sequents[member]
                    previous_row = earlier[selector]
                    prior_digests = set(previous_row.get('prior_original_sequent_digests', ()))
                    if previous_sequent != current:
                        if (file in window_files or previous_row.get('kernel_rule') or row.get('kernel_rule') or
                                not same_sequent_up_to_invented_types(previous_sequent, current)):
                            raise ValueError(f'Original sequent differs at {selector}')
                        prior_digests.add(sha256(previous_sequent).hexdigest())
                    prior_digests.discard(sha256(current).hexdigest())
                    if prior_digests:
                        row['prior_original_sequent_digests'] = sorted(prior_digests)
                original_sequents[member] = current
            if reuse_checked_corpus and (rows != old.get(file) or data != published.read('hol-light/' + file)):
                raise ValueError(f'Reusing the checked corpus requires identical source bytes and proof correspondence in {file}')
            update_prerequisites(reference, generated, selectors)
            updates_by_file[file] = rows
            store_file(tree, file, data)

        all_rows = []
        for file in sorted(old.keys() | updates_by_file.keys()):
            if file in updates_by_file:
                all_rows.extend(updates_by_file[file])
            else:
                all_rows.extend(old[file])
                store_file(tree, file, published.read('hol-light/' + file))
        selected = proof_keys(all_rows)
        for name in ('unplaced.tsv', 'repeated-source-visits.tsv'):
            old_lines = published.read(REFERENCE + name).decode().splitlines()
            lines = [line for line in old_lines if line.split('\t', 1)[0] not in selected]
            for generated in candidates:
                for line in (generated / 'miz3-reference' / name).read_text().splitlines():
                    selector = line.split('\t', 1)[0]
                    if selector not in selected and selector_file(selector) in updates_by_file:
                        lines.append(line)
            (reference / name).write_text(''.join(line + '\n' for line in dict.fromkeys(lines)))

    (reference / 'correspondence.jsonl').write_text(''.join(json.dumps(row, sort_keys=True) + '\n' for row in all_rows))
    with ZipFile(reference / 'original-sequents.zip', 'w', ZIP_DEFLATED) as archive:
        for selector in sorted(selected):
            member = md5(selector.encode()).hexdigest() + '.sequent'
            archive.writestr(member, original_sequents[member])
    count = len(all_rows)
    print(f'{count} selected proofs, {count - sum(map(len, old.values()))} added', flush=True)
    if (updates or native_inputs) and not reuse_checked_corpus:
        pack(stock, output / CORPUS, [previous / CORPUS, *native_inputs], spans, source_tree=tree)
        index_additional_checked_proofs(output / CORPUS, reference, selected)
    else:
        shutil.copyfile(previous / CORPUS, output / CORPUS)
    runtime = verified_importer(state, stock, reference, pin.decode().strip(), previous_importer)
    release(stock, tree, output / SOURCE, sorted(receipts.iterdir()), output / CORPUS, proof_calls, history,
            provenance_history=provenance_history, importer_snapshot=runtime)
    with ZipFile(output / SOURCE) as source, ZipFile(output / CORPUS) as corpus:
        result = audit(stock, source, corpus)
        if count != result['source_positions']:
            raise ValueError('The audited proof count differs from the selected positions')
        (output / f'hol-light-miz3-original-file-coverage-{count}.csv').write_bytes(source.read(REFERENCE + 'original-file-coverage.csv'))
        files = set()
        prior_count = sum(map(len, old.values()))
        prior_evidence = previous / f'hol-light-miz3-file-evidence-{prior_count}.jsonl.gz'
        with gzip.open(output / f'hol-light-miz3-file-evidence-{count}.jsonl.gz', 'wt') as report:
            for row in evidence_rows(source, corpus, state, spans, stock, evidence_spans,
                                     prior_evidence=prior_evidence if prior_evidence.is_file() else None):
                files.add(row['file'])
                report.write(json.dumps(row, sort_keys=True) + '\n')
        if len(files) != result['original_files']:
            raise ValueError('The evidence ledger omits original sources')
    (output / 'audit.json').write_text(json.dumps(result, indent=2) + '\n')
    return result


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--stock', required=True, type=Path)
    parser.add_argument('--previous', required=True, type=Path, help='directory containing the previous source and corpus ZIPs')
    parser.add_argument('--out', required=True, type=Path)
    parser.add_argument('--spans', required=True, type=Path)
    parser.add_argument('--evidence-spans', type=Path, action='append', default=[],
                        help='additional original parser spans for the file evidence ledger')
    parser.add_argument('--proof-calls', required=True, type=Path)
    parser.add_argument('--state', type=Path, help='restored runtime modules and generator evidence')
    parser.add_argument('--update', action='append', nargs=3, default=[], metavar=('FILE', 'CANDIDATE', 'RECEIPT'))
    parser.add_argument('--update-window', action='append', nargs=3, default=[],
                        metavar=('FILE', 'CANDIDATE', 'RECEIPTS'),
                        help='update a file whose original fresh sessions have separate byte-range receipts')
    parser.add_argument('--native', action='append', default=[], type=Path)
    parser.add_argument('--reuse-checked-corpus', action='store_true',
                        help='reuse the previous proof ZIP when adding verification receipts to identical source proofs')
    parser.add_argument('--typing-baseline', action='append', default=[], type=Path,
                        help='backfill the file-level typing history from an earlier source ZIP')
    args = parser.parse_args()
    updated = [(file, Path(candidate), Path(receipt)) for file, candidate, receipt in args.update]
    windows = [(file, Path(candidate), Path(receipt)) for file, candidate, receipt in args.update_window]
    print(extend(args.stock, args.previous, args.out, updated, args.native, args.spans, args.proof_calls,
                 args.state, args.typing_baseline, windows, reuse_checked_corpus=args.reuse_checked_corpus,
                 evidence_spans=args.evidence_spans))

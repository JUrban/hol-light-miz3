#!/usr/bin/env python3
"""Index archived evidence for the original sequents that still need proof checks."""
import argparse
import csv
from functools import cache
from hashlib import md5, sha256
import json
from pathlib import Path, PurePosixPath
from zipfile import ZipFile


def table(archive, member):
    return csv.DictReader(archive.read(member).decode().splitlines(), delimiter='\t')


def binding_replay(state, failure, context, runtimes):
    profile = context.get('profile.json', {})
    selector = failure['selector']
    if (not profile.get('source_commit') or not profile.get('ordinary_shared_parent') or
            len(profile.get('roots', [])) != 1 or not profile.get('shared_needs_in_order') or
            selector not in profile.get('selected_target_positions', []) or
            any(runtime['status'] != 'verified' for runtime in runtimes.values())):
        return None
    if runtimes['producer']['modules'] != runtimes['reader']['modules']:
        return None
    parts = PurePosixPath(failure['run']).parts
    if len(parts) != 3 or parts[0] != 'runs' or '..' in parts:
        return None
    relative = Path(parts[1]) / 'archives' / (parts[2] + '.zip')
    if not (state / relative).is_file():
        return None
    argv = ['python3', 'handoff/resume.py', 'binding', '--root', 'STOCK', '--state', 'STATE',
            '--archive', 'STATE/' + relative.as_posix(), '--selector', selector, '--out', 'NEW_REPLAY']
    detail = failure['detail']
    if failure['producer'] == 'timeout' and detail.endswith('s') and detail[:-1].isdecimal():
        argv.extend(('--seconds', detail[:-1]))
    return dict(archive=relative.as_posix(), argv=argv)


def cases(archive, state=None):
    members = set(archive.namelist())
    gaps = {}
    for row in table(archive, 'outstanding-profile-sequents.tsv'):
        gaps.setdefault(row['selector'], []).append([row['profile'], row['original_sequent_md5']])

    @cache
    def load_context(run):
        context = {}
        for name in ('profile.json', 'run.json'):
            if run + name in members:
                context[name] = json.loads(archive.read(run + name))
        return context

    @cache
    def inventory(run):
        path = run + 'inventory.tsv'
        if path not in members:
            return {}
        return dict(line.split('\t', 1) for line in archive.read(path).decode().splitlines())

    @cache
    def module_status(digest):
        path = state / 'modules' / (digest + '.ml')
        if not path.is_file():
            return 'missing'
        return 'verified' if sha256(path.read_bytes()).hexdigest() == digest else 'digest_mismatch'

    @cache
    def runtimes(run):
        result = {}
        for role, name in (('producer', 'toolchain-runtime.tsv'), ('reader', 'reader-toolchain-runtime.tsv')):
            member = run + name
            if member not in members:
                result[role] = dict(status='manifest_missing')
                continue
            modules = []
            for line in archive.read(member).decode().splitlines():
                module, digest = line.split('\t', 1)
                if len(digest) != 64 or any(c not in '0123456789abcdef' for c in digest):
                    raise ValueError(f'Invalid runtime digest for {module} in {member}')
                modules.append(dict(module=module, sha256=digest, status=module_status(digest)))
            status = 'verified' if all(m['status'] == 'verified' for m in modules) else 'snapshot_incomplete'
            result[role] = dict(status=status, manifest=member, modules=modules)
        return result

    for failure in table(archive, 'outstanding-bindings.tsv'):
        selector = failure['selector']
        run = failure['run']
        stem = run + 'proofs/' + md5(selector.encode()).hexdigest()
        sequent = stem + '.sequent'
        original = inventory(run).get(selector)
        checked_digest = None
        if sequent in members:
            data = archive.read(sequent)
            if original and md5(data).hexdigest() != original:
                raise ValueError(f'Original inventory and serialized sequent disagree at {selector} in {run}')
            checked_digest = sha256(data).hexdigest()
        evidence = [name for name in (
            run + 'profile.json', run + 'run.json', run + 'inventory.tsv', run + 'load-trace.tsv',
            run + 'toolchain-runtime.tsv', run + 'reader-toolchain-runtime.tsv',
            run + 'source-prefixes.json', run + 'source-compatibility.json',
            run + 'private-module-observer.ml', run + 'context.tsv',
            run + 'proofs/results.tsv', run + 'disk.tsv', stem + '.miz', sequent, stem + '.diagnostic',
            run + 'original.log', run + 'original.log.gz', run + 'independent.log', run + 'independent.log.gz',
            run + 'original.exit.json', run + 'independent.exit.json',
        ) if name in members]
        record = dict(failure, original_sequent_md5=original, serialized_sequent_sha256=checked_digest,
                      contexts=load_context(run), observed_profile_sequents=gaps.get(selector, []), evidence_members=evidence)
        if state is not None:
            record['runtime_snapshots'] = runtimes(run)
            replay = binding_replay(state, failure, record['contexts'], record['runtime_snapshots'])
            if replay is not None:
                record['binding_replay'] = replay
        yield record


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--corpus', type=Path, required=True)
    parser.add_argument('--selector')
    parser.add_argument('--state', type=Path, help='restored checkpoint state containing runtime modules')
    args = parser.parse_args()
    count = 0
    with ZipFile(args.corpus) as archive:
        for record in cases(archive, args.state):
            if args.selector is None or args.selector == record['selector']:
                print(json.dumps(record, sort_keys=True))
                count += 1
    if args.selector and count == 0:
        parser.error('No outstanding archived attempt for this selector')

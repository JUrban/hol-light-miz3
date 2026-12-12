#!/usr/bin/env python3
"""Index archived evidence for the original sequents that still need proof checks."""
import argparse
import csv
from functools import cache
from hashlib import md5, sha256
import json
from pathlib import Path, PurePosixPath
from zipfile import ZipFile

JORDAN_ARTICLES = ('Jordan/misc_defs_and_lemmas.ml', 'Jordan/metric_spaces.ml',
                   'Jordan/jordan_curve_theorem.ml')
APERY_SUFFIX_RUN = 'runs/apery-original-suffix-native-after-boundary-certificate-strict-types/selected-original-suffix/'


def table(archive, member):
    return csv.DictReader(archive.read(member).decode().splitlines(), delimiter='\t')


def restored_archive(state, run):
    parts = PurePosixPath(run).parts
    if len(parts) != 3 or parts[0] != 'runs' or '..' in parts:
        return None
    relative = Path(parts[1]) / 'archives' / (parts[2] + '.zip')
    return relative if (state / relative).is_file() else None


def corpus_binding_flags(profile, selector, loaded_files=()):
    unsupported = ('source_mode', 'source_prefix', 'source_compatibility',
                   'source_window_context', 'original_driver', 'ordinary_parent_extension', 'replay_driver',
                   'presentation_renderer', 'native_inference_seconds', 'explicit_timeouts')
    roots = profile.get('roots', [])
    source = selector.split(':', 2)[1] if selector.startswith('@binding:') else ''
    directories = set(profile.get('binding_directories', []))
    if (profile.get('scope') not in (None, 'selected bindings') or not profile.get('profile') or not roots or
            any(profile.get(key) for key in unsupported)):
        return None
    prefixes = profile.get('ordinary_source_prefixes', {})
    through = (profile.get('through_binding') or '').split(':')
    target = through[1] if len(through) == 6 and through[0] == '@binding' else None
    if prefixes:
        if len(roots) != 1 or roots[0] not in prefixes:
            return None
        if 'original_window' in prefixes[roots[0]]:
            if len(prefixes) != 1 or profile.get('through_binding') or source != roots[0]:
                return None
        elif target not in prefixes or any('original_window' in receipt for receipt in prefixes.values()):
            return None
    if source not in roots and source != target and not any(source.startswith(d + '/') for d in directories):
        directory = PurePosixPath(source).parent.as_posix()
        if source not in loaded_files or directory == '.':
            return None
        directories.add(directory)
    requested = profile.get('selected_target_positions', [])
    if requested and selector not in requested:
        return None
    flags = ['--profile', profile['profile'], '--entry-bindings-only', '--binding', selector]
    for key in ('ordinary_shared_parent', 'follow_first_needs', 'checker_before_source', 'prefer_original_tactic'):
        if profile.get(key):
            flags.append('--' + key.replace('_', '-'))
    first = profile.get('shared_first_need')
    needs = profile.get('shared_needs_in_order', [])
    if needs and first != needs[0]:
        return None
    if first:
        flags.extend(('--shared-first-need', first))
    for need in needs[1:]:
        flags.extend(('--additional-shared-need', need))
    for directory in sorted(directories):
        flags.extend(('--include-binding-directory', directory))
    for source in profile.get('private_module_sources', []):
        flags.extend(('--private-module-source', source))
    for file, offset in profile.get('local_sites', []):
        flags.extend(('--local-site', f'{file}:{offset}'))
    return flags


def binding_replay(state, failure, context, runtimes):
    profile = context.get('profile.json', {})
    selector = failure['selector']
    if (not profile.get('source_commit') or not profile.get('ordinary_shared_parent') or
            len(profile.get('roots', [])) != 1 or not profile.get('shared_needs_in_order') or
            profile.get('ordinary_source_prefixes') or profile.get('original_driver') or profile.get('prefer_original_tactic') or
            selector not in profile.get('selected_target_positions', []) or
            any(runtime['status'] != 'verified' for runtime in runtimes.values())):
        return None
    if runtimes['producer']['modules'] != runtimes['reader']['modules']:
        return None
    relative = restored_archive(state, failure['run'])
    if relative is None:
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
    def loaded_files(run):
        path = run + 'load-trace.tsv'
        if path not in members:
            return set()
        return {line.split('\t', 1)[0] for line in archive.read(path).decode().splitlines()}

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

    @cache
    def jordan_context(run):
        profile = load_context(run).get('profile.json', {})
        entry = profile.get('next_original_source')
        if (profile.get('original_driver') != 'Jordan/make.ml' or entry not in JORDAN_ARTICLES
                or profile.get('roots') != [entry] or not profile.get('ordinary_shared_parent')):
            return None
        references = profile.get('preloaded_source_references', [])
        if references not in ([], ['labels_flag', 'EVERY_STEP_TAC']):
            return None
        snapshots = runtimes(run)
        producer, reader = snapshots['producer'], snapshots['reader']
        if (producer['status'] != 'verified' or (reader['status'] != 'manifest_missing' and
                (reader['status'] != 'verified' or producer['modules'] != reader['modules']))):
            return None
        relative = restored_archive(state, run)
        if relative is None:
            return None
        with ZipFile(state / relative) as original:
            if ('source-prefix.ml' not in original.NameToInfo or
                    json.loads(original.read('profile.json')) != profile or
                    sha256(original.read('source-prefix.ml')).hexdigest() != profile['original_driver_prefix_sha256']):
                return None
        return relative, 75 if references else 300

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
        if run == APERY_SUFFIX_RUN and checked_digest and selector.startswith('@binding:Examples/apery.ml:'):
            record['apery_suffix_replay'] = dict(argv=[
                'python3', 'handoff/replay_apery_boundary.py', '--root', 'STOCK', '--out', 'NEW_REPLAY',
                '--suffix', '--corpus', 'CORPUS', '--selector', selector],
                uses_checked_boundary_certificate=True, original_sequent_sha256=checked_digest)
        if state is not None:
            record['runtime_snapshots'] = runtimes(run)
            replay = binding_replay(state, failure, record['contexts'], record['runtime_snapshots'])
            if replay is not None:
                record['binding_replay'] = replay
            if original and (jordan := jordan_context(run)) is not None:
                relative, seconds = jordan
                argv = ['python3', 'handoff/replay_jordan_refinements.py', '--root', 'STOCK',
                        '--archive', 'STATE/' + relative.as_posix(), '--modules', 'STATE/modules',
                        '--prefix', 'ORIGINAL_JORDAN_PREFIX', '--selector', selector, '--out', 'NEW_REPLAY',
                        '--seconds', str(seconds)]
                record['jordan_replay'] = dict(archive=relative.as_posix(), argv=argv,
                                               required_environment=['MIZ3_DMTCP_CACHE'])
            if ('binding_replay' not in record and 'jordan_replay' not in record and original and
                    run + 'load-trace.tsv' in members and
                    corpus_binding_flags(record['contexts'].get('profile.json', {}), selector, loaded_files(run)) is not None):
                snapshots = record['runtime_snapshots']
                producer, reader = snapshots['producer'], snapshots['reader']
                if producer['status'] == 'verified' and (reader['status'] == 'manifest_missing' or
                        (reader['status'] == 'verified' and reader['modules'] == producer['modules'])):
                    argv = ['python3', 'handoff/resume.py', 'corpus-binding', '--root', 'STOCK',
                            '--state', 'STATE', '--corpus', 'CORPUS', '--run', run,
                            '--selector', selector, '--out', 'NEW_REPLAY']
                    detail = failure['detail']
                    if failure['producer'] == 'timeout' and detail.endswith('s') and detail[:-1].isdecimal():
                        argv.extend(('--seconds', detail[:-1]))
                    record['corpus_replay'] = dict(run=run, argv=argv)
                    if record['contexts']['profile.json'].get('through_binding'):
                        record['corpus_replay']['required_state_members'] = ['work/spans.tsv']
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

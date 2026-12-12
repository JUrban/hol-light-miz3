#!/usr/bin/env python3
"""Prepare pinned HOL, restore the migration checkpoint, and resume a native batch series."""
import argparse
from hashlib import md5, sha256
import json
import os
from pathlib import Path, PurePosixPath
import re
from shlex import join
import shutil
import subprocess
import sys
from tempfile import NamedTemporaryFile
from zipfile import ZipFile

from index_outstanding import corpus_binding_flags

HERE = Path(__file__).resolve().parent
PIN = '433477862bb90b328a593e012e09390e99b2439b'
SERIES = {
    'group': ('work/repair-wave-296-progressive-group-theory', 150),
    'ring': ('work/repair-wave-307-progressive-ring-theory', 150),
    'paths': ('paths-progressive', 180),
    'integration': ('integration-progressive', 180),
    'realanalysis': ('realanalysis-progressive', 360),
    'measure': ('measure-progressive', 360),
    'transcendence': ('transcendence-progressive', 360),
}

def digest(path):
    with path.open('rb') as src:
        h = sha256()
        for block in iter(lambda: src.read(1024*1024), b''):
            h.update(block)
        return h.hexdigest()

def git(root, *args):
    return subprocess.check_output(['git','-C',str(root),*args])

def pin(root):
    if git(root,'rev-parse','HEAD').decode().strip() != PIN:
        raise SystemExit('Use the pinned original HOL Light checkout for --root. See HANDOFF.md.')

def prepare(root):
    pin(root)
    incoming = HERE.parent / 'miz3'
    for p in sorted(incoming.iterdir()):
        if p.suffix not in ('.py','.ml') and p.name != 'HOL_IMPORT.md':
            continue
        target = root/'miz3'/p.name
        if target.exists():
            if target.read_bytes() == p.read_bytes():
                continue
            original = subprocess.run(['git','-C',str(root),'show','HEAD:miz3/'+p.name],capture_output=True)
            if original.returncode or target.read_bytes()!=original.stdout:
                raise SystemExit('Preserve your local changes before preparing '+str(target))
        shutil.copy2(p,target)
    print('Prepared the Miz3 toolchain on HOL Light',PIN)

def restore(state):
    manifest = json.loads((HERE/'checkpoint.json').read_text())
    state.mkdir(parents=True,exist_ok=True)
    for part in manifest['parts']:
        source = HERE/'checkpoint'/part['file']
        if digest(source)!=part['sha256']:
            raise ValueError('Invalid checkpoint part '+source.name)
        with ZipFile(source) as z:
            for member in z.infolist():
                name = PurePosixPath(member.filename)
                if name.is_absolute() or '..' in name.parts:
                    raise ValueError(name)
                dest = state.joinpath(*name.parts)
                if state.resolve() not in dest.resolve().parents:
                    raise ValueError(dest)
                dest.parent.mkdir(parents=True,exist_ok=True)
                if dest.exists():
                    with z.open(member) as src, dest.open('rb') as seen:
                        for b in iter(lambda:src.read(1024*1024),b''):
                            if seen.read(len(b))!=b:raise ValueError('Modified state: '+str(dest))
                        if seen.read(1):raise ValueError('Modified state: '+str(dest))
                    continue
                with z.open(member) as src, NamedTemporaryFile(dir=dest.parent,delete=False) as tmp:
                    shutil.copyfileobj(src,tmp)
                Path(tmp.name).replace(dest)
    print('Restored',manifest['member_count'],'checkpoint members into',state)

def restore_runtime(table, state, frozen):
    frozen.mkdir(parents=True, exist_ok=True)
    for row in table.decode().splitlines():
        name, expected = row.split('\t')
        if Path(name).name != name or len(expected) != 64 or any(c not in '0123456789abcdef' for c in expected):
            raise ValueError(f'Invalid archived runtime module {name}')
        src = state / 'modules' / (expected + '.ml')
        if digest(src) != expected:
            raise ValueError(f'Archived runtime digest differs for {name}')
        shutil.copyfile(src, frozen / name)


def batch(args):
    root=args.root.resolve()
    pin(root)
    relative, seconds = SERIES[args.series]
    state = args.state.resolve()
    out = state / relative
    archives=sorted((out/'archives').glob('*.zip'))
    if not archives:raise SystemExit('Restore the checkpoint first.')
    selected={}
    manifest=None
    context=None
    for path in archives:
        with ZipFile(path) as z:
            meta=json.loads(z.read('profile.json'))
            table=z.read('toolchain-runtime.tsv')
            assert z.testzip() is None and table==z.read('reader-toolchain-runtime.tsv')
            profile, needs = meta['profile'], meta['shared_needs_in_order']
            if manifest is None:
                manifest, context = table, (profile, needs)
            if (manifest != table or context != (profile, needs) or meta['source_commit'] != PIN or
                    meta.get('source_prefix') or meta.get('source_compatibility')):
                raise ValueError(f'Original source context or runtime differs in {path}')
            inventory=dict(row.split('\t',1) for row in z.read('inventory.tsv').decode().splitlines())
            for ident in meta['selected_target_positions']:
                original=inventory[ident]
                if selected.setdefault(ident,original)!=original:
                    raise ValueError(f'Conflicting original sequents for {ident} in {path}')
    frozen=state/'batch-runtimes'/args.series
    restore_runtime(manifest, state, frozen)
    profile, needs = context
    cmd=[sys.executable,'-Bu',str(root/'miz3/run_hol_miz3_batches.py'),'--root',str(root),'--out',str(out),
         '--runtime-dir',str(frozen),'--profile',profile,'--batch-size','48','--jobs',str(args.jobs),
         '--seconds',str(seconds),'--load-seconds',str(args.load_seconds)]
    for need in needs:cmd+=['--initial-need',need]
    print(f'{len(archives)} sealed batches, {len(selected)} attempted positions, profile {profile}',flush=True)
    if args.plan: print(join(cmd))
    else:subprocess.run(cmd,check=True)

def original_sequent(archive, selector):
    rows = (line.split('\t', 1) for line in archive.read('inventory.tsv').decode().splitlines())
    return dict(rows)[selector]


def binding(args):
    root = args.root.resolve()
    pin(root)
    output = args.out.resolve()
    state = args.state.resolve()
    if output.exists() and any(output.iterdir()):
        raise ValueError('Choose an empty output directory for the binding replay')
    member = 'proofs/' + md5(args.selector.encode()).hexdigest() + '.sequent'
    with ZipFile(args.archive) as archive:
        profile = json.loads(archive.read('profile.json'))
        if (profile.get('source_commit') != PIN or len(profile.get('roots', [])) != 1 or
                profile.get('ordinary_source_prefixes') or profile.get('original_driver')):
            raise ValueError('Choose an archived native batch of one original source')
        if args.selector not in profile.get('selected_target_positions', []):
            raise ValueError('This archive did not attempt the requested binding')
        needs = profile.get('shared_needs_in_order')
        if not needs or not profile.get('ordinary_shared_parent'):
            raise ValueError('The archive does not record an ordinary shared batch context')
        table = archive.read('toolchain-runtime.tsv')
        if table != archive.read('reader-toolchain-runtime.tsv'):
            raise ValueError('The archive uses different producer and reader runtimes')
        expected = original_sequent(archive, args.selector)
        serialized = archive.read(member) if member in archive.NameToInfo else None
        if serialized is not None and md5(serialized).hexdigest() != expected:
            raise ValueError('The archived sequent does not match the original inventory')

    frozen = output.with_name(output.name + '-runtime')
    restore_runtime(table, state, frozen)
    command = [sys.executable, '-Bu', str(root / 'miz3/run_hol_miz3_batches.py'),
               '--root', str(root), '--out', str(output), '--runtime-dir', str(frozen),
               '--profile', profile['profile'], '--binding', args.selector,
               '--batch-size', '1', '--jobs', '1', '--seconds', str(args.seconds),
               '--load-seconds', str(args.load_seconds)]
    for need in needs:
        command.extend(('--initial-need', need))
    for file, offset in profile.get('local_sites', []):
        command.extend(('--local-site', f'{file}:{offset}'))
    if prefix := profile.get('source_prefix'):
        spans = args.spans.resolve() if args.spans else state / 'work/spans.tsv'
        if not spans.is_file():
            raise ValueError('The archived source prefix requires its original parser offsets')
        command.extend(('--through-binding', prefix['through_binding'], '--spans', str(spans)))
    if compatibility := profile.get('source_compatibility'):
        repair = frozen / 'source-compatibility.json'
        repair.write_text(json.dumps(compatibility, indent=2) + '\n')
        command.extend(('--compatibility-repairs', str(repair)))
    print(f'Archived original sequent {expected} for {args.selector}', flush=True)
    if args.plan:
        print(join(command))
        return
    subprocess.run(command, check=True)
    path, = (output / 'archives').glob('*.zip')
    with ZipFile(path) as replay:
        observed = json.loads(replay.read('profile.json'))
        keys = ('source_commit', 'roots', 'shared_needs_in_order', 'source_prefix', 'source_compatibility')
        if (any(observed.get(key) != profile.get(key) for key in keys) or
                original_sequent(replay, args.selector) != expected):
            raise ValueError('The replay did not observe the archived original sequent in its recorded context')
        if serialized is not None and member in replay.NameToInfo and replay.read(member) != serialized:
            raise ValueError('The serialized replay sequent differs from the original archive')
    print(f'Matched archived original sequent in {path}', flush=True)


def phrase_replay(root, profile, spans):
    recorded = profile.get('ordinary_source_prefixes', {})
    if not recorded:
        return {}, []
    driver, = profile['roots']
    sys.path.insert(0, str(HERE.parent / 'miz3'))
    from run_hol_miz3 import phrase_prefixes, source_window
    if len(recorded) == 1 and (window := recorded[driver].get('original_window')):
        path = PurePosixPath(driver)
        if path.is_absolute() or '..' in path.parts:
            raise ValueError(f'Invalid archived source path {driver}')
        receipt = recorded[driver]
        original = (root / driver).read_bytes()
        data = source_window(original, *window)
        if (len(data) != receipt['bytes'] or sha256(original).hexdigest() != receipt['original_sha256'] or
                sha256(data).hexdigest() != receipt['prefix_sha256']):
            raise ValueError(f'The checkout differs from the original source window in {driver}')
        return {driver: data}, ['--source-window', *map(str, window)]
    if not spans.is_file():
        raise ValueError('The archived source prefix requires its original parser offsets')
    through = profile['through_binding']
    target = through.split(':')[1]
    prefixes = {}
    for file, receipt in recorded.items():
        path = PurePosixPath(file)
        if path.is_absolute() or '..' in path.parts:
            raise ValueError(f'Invalid archived source path {file}')
        original = (root / file).read_bytes()
        data = original[:receipt['bytes']]
        if (not data or len(data) != receipt['bytes'] or
                sha256(original).hexdigest() != receipt['original_sha256'] or
                sha256(data).hexdigest() != receipt['prefix_sha256']):
            raise ValueError(f'The checkout differs from the original prefix of {file}')
        prefixes[file] = data
    route = [driver]
    while route[-1] != target:
        load = re.search(rb'(?m)^(?:loadt|loads|needs)[ \t]+"([^"\n]+)"[ \t]*;;\Z', prefixes[route[-1]])
        child = load[1].decode() if load else None
        if child not in prefixes or child in route:
            raise ValueError(f'The archived original load route is incomplete at {route[-1]}')
        route.append(child)
    if set(route) != prefixes.keys():
        raise ValueError('The archived driver prefixes name files outside the original load route')
    via = route[1:-1]
    if phrase_prefixes(root, driver, through, spans, via=via) != prefixes:
        raise ValueError('The original parser offsets give different source prefixes')
    flags = ['--through-binding', through, '--spans', str(spans)]
    for file in via:
        flags.extend(('--prefix-via', file))
    return prefixes, flags


def corpus_binding(args):
    root = args.root.resolve()
    pin(root)
    output = args.out.resolve()
    if output.exists() and any(output.iterdir()):
        raise ValueError('Choose an empty output directory for the binding replay')
    prefix = ''
    if args.corpus:
        run = PurePosixPath(args.run or '')
        if len(run.parts) != 3 or run.parts[0] != 'runs' or '..' in run.parts:
            raise ValueError('Supply the original runs/PROFILE/ATTEMPT path with --corpus')
        prefix = run.as_posix() + '/'
    elif args.run:
        raise ValueError('--run requires --corpus')
    stem = 'proofs/' + md5(args.selector.encode()).hexdigest()
    with ZipFile(args.corpus or args.archive) as archive:
        if args.corpus and json.loads(archive.read('summary.json'))['commit'] != PIN:
            raise ValueError('The selected corpus uses a different original revision')
        profile = json.loads(archive.read(prefix + 'profile.json'))
        traces = [line.split('\t', 1) for line in archive.read(prefix + 'load-trace.tsv').decode().splitlines()]
        flags = corpus_binding_flags(profile, args.selector, {file for file, _ in traces})
        if profile.get('source_commit', PIN) != PIN or flags is None:
            raise ValueError('This attempt requires a different original source replay')
        spans = args.spans.resolve() if args.spans else args.state.resolve() / 'work/spans.tsv'
        prefixes, prefix_flags = phrase_replay(root, profile, spans)
        table = archive.read(prefix + 'toolchain-runtime.tsv')
        reader = prefix + 'reader-toolchain-runtime.tsv'
        if reader in archive.NameToInfo and archive.read(reader) != table:
            raise ValueError('The archive uses different producer and reader runtimes')
        inventory = dict(line.split('\t', 1) for line in archive.read(prefix + 'inventory.tsv').decode().splitlines())
        expected = inventory.get(args.selector)
        if expected is None:
            raise ValueError('The archive did not record an original sequent for this selector')
        member = prefix + stem + '.sequent'
        serialized = archive.read(member) if member in archive.NameToInfo else None
        if serialized is not None and md5(serialized).hexdigest() != expected:
            raise ValueError('The archived sequent does not match the original inventory')
        if not traces:
            raise ValueError('The archive does not record original source loads')
        for file, recorded in traces:
            path = PurePosixPath(file)
            if path.is_absolute() or '..' in path.parts:
                raise ValueError(f'Invalid archived source path {file}')
            data = prefixes[file] if file in prefixes else (root / file).read_bytes()
            if md5(data).hexdigest() != recorded:
                raise ValueError(f'The checkout differs from the original loaded source {file}')

    frozen = output.with_name(output.name + '-runtime')
    restore_runtime(table, args.state.resolve(), frozen)
    runner = HERE.parent / 'miz3/run_hol_miz3_corpus.py'
    command = [sys.executable, '-Bu', str(runner), '--root', str(root), '--out', str(output),
               '--runtime-dir', str(frozen), '--profiles-at-once', '1', '--jobs', '1',
               '--seconds', str(args.seconds), '--load-seconds', str(args.load_seconds), *flags, *prefix_flags]
    print(f'Archived original sequent {expected} for {args.selector}', flush=True)
    if args.plan:
        print(join(command))
        return
    subprocess.run(command, check=True)
    path, = (output / 'archives').glob('*.zip')
    with ZipFile(path) as replay:
        observed = json.loads(replay.read('profile.json'))
        if (observed['roots'] != profile['roots'] or corpus_binding_flags(observed, args.selector) != flags or
                observed.get('ordinary_source_prefixes') != profile.get('ordinary_source_prefixes') or
                observed.get('through_binding') != profile.get('through_binding') or
                original_sequent(replay, args.selector) != expected):
            raise ValueError('The replay did not observe the archived original sequent in its recorded context')
        received = stem + '.sequent'
        if serialized is not None and received in replay.NameToInfo and replay.read(received) != serialized:
            raise ValueError('The serialized replay sequent differs from the original archive')
        if 'proofs/results.tsv' in replay.NameToInfo:
            for row in replay.read('proofs/results.tsv').decode().splitlines():
                selector, status, detail, _ = row.split('\t', 3)
                if selector == args.selector:
                    print(f'{selector}\t{status}\t{detail}')
        elif 'original.exit.json' in replay.NameToInfo:
            print(replay.read('original.exit.json').decode().strip())
    print(f'Matched archived original sequent in {path}', flush=True)


p=argparse.ArgumentParser(description=__doc__)
sub=p.add_subparsers(dest='command',required=True)
s=sub.add_parser('prepare');s.add_argument('--root',required=True,type=Path)
s=sub.add_parser('restore');s.add_argument('--state',required=True,type=Path)
s=sub.add_parser('batch');s.add_argument('series',choices=SERIES);s.add_argument('--root',required=True,type=Path)
s.add_argument('--state',required=True,type=Path);s.add_argument('--jobs',type=int,default=1)
s.add_argument('--load-seconds',type=int,default=28800);s.add_argument('--plan',action='store_true')
s=sub.add_parser('binding',help='replay one binding from a restored native batch')
s.add_argument('--root',required=True,type=Path)
s.add_argument('--state',required=True,type=Path)
s.add_argument('--archive',required=True,type=Path)
s.add_argument('--selector',required=True)
s.add_argument('--out',required=True,type=Path)
s.add_argument('--spans',type=Path,help='recorded parser offsets for an archived prefix')
s.add_argument('--seconds',type=int,default=360)
s.add_argument('--load-seconds',type=int,default=28800)
s.add_argument('--plan',action='store_true')
s=sub.add_parser('corpus-binding',help='replay one binding from an original corpus load profile')
s.add_argument('--root',required=True,type=Path)
s.add_argument('--state',required=True,type=Path)
archive_input=s.add_mutually_exclusive_group(required=True)
archive_input.add_argument('--archive',type=Path,help='one sealed corpus profile archive')
archive_input.add_argument('--corpus',type=Path,help='published checked corpus ZIP')
s.add_argument('--run',help='archived runs/PROFILE/ATTEMPT path inside the checked corpus ZIP')
s.add_argument('--selector',required=True)
s.add_argument('--out',required=True,type=Path)
s.add_argument('--spans',type=Path,help='recorded parser offsets for an archived prefix')
s.add_argument('--seconds',type=int,default=360)
s.add_argument('--load-seconds',type=int,default=28800)
s.add_argument('--plan',action='store_true')
args=p.parse_args()
if args.command=='prepare':prepare(args.root.resolve())
elif args.command=='restore':restore(args.state.resolve())
elif args.command=='batch':
    if args.jobs<1 or args.load_seconds<1:p.error('Supply positive limits.')
    batch(args)
else:
    if args.seconds<1 or args.load_seconds<1:p.error('Supply positive limits.')
    if args.command=='corpus-binding':corpus_binding(args)
    else:binding(args)

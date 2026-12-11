#!/usr/bin/env python3
"""Prepare pinned HOL, restore the migration checkpoint, and resume a native batch series."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path, PurePosixPath
from shlex import join
import shutil
import subprocess
import sys
from tempfile import NamedTemporaryFile
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent
PIN = '433477862bb90b328a593e012e09390e99b2439b'
SERIES = {
    'group': ('work/repair-wave-296-progressive-group-theory', 150),
    'ring': ('work/repair-wave-307-progressive-ring-theory', 150),
    'paths': ('paths-progressive', 180),
    'integration': ('integration-progressive', 180),
    'realanalysis': ('realanalysis-progressive', 360),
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
    frozen.mkdir(parents=True,exist_ok=True)
    for row in manifest.decode().splitlines():
        name,expected=row.split('\t')
        assert Path(name).name==name
        src=state/'modules'/(expected+'.ml')
        assert digest(src)==expected
        shutil.copyfile(src,frozen/name)
    profile, needs = context
    cmd=[sys.executable,'-Bu',str(root/'miz3/run_hol_miz3_batches.py'),'--root',str(root),'--out',str(out),
         '--runtime-dir',str(frozen),'--profile',profile,'--batch-size','48','--jobs',str(args.jobs),
         '--seconds',str(seconds),'--load-seconds',str(args.load_seconds)]
    for need in needs:cmd+=['--initial-need',need]
    print(f'{len(archives)} sealed batches, {len(selected)} attempted positions, profile {profile}',flush=True)
    if args.plan: print(join(cmd))
    else:subprocess.run(cmd,check=True)

p=argparse.ArgumentParser(description=__doc__)
sub=p.add_subparsers(dest='command',required=True)
s=sub.add_parser('prepare');s.add_argument('--root',required=True,type=Path)
s=sub.add_parser('restore');s.add_argument('--state',required=True,type=Path)
s=sub.add_parser('batch');s.add_argument('series',choices=SERIES);s.add_argument('--root',required=True,type=Path)
s.add_argument('--state',required=True,type=Path);s.add_argument('--jobs',type=int,default=1)
s.add_argument('--load-seconds',type=int,default=28800);s.add_argument('--plan',action='store_true')
args=p.parse_args()
if args.command=='prepare':prepare(args.root.resolve())
elif args.command=='restore':restore(args.state.resolve())
else:
    if args.jobs<1 or args.load_seconds<1:p.error('Supply positive limits.')
    batch(args)

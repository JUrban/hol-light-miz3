#!/usr/bin/env python3
"""Load rewritten extension files in independent forks of a stock HOL Light core."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
import os
from pathlib import Path
import tempfile
import shutil
from zipfile import ZipFile

from hol_miz3_worker import DeferredHOL, WarmHOL
from verify_miz3_sources import bootstrap, returned_source_files, verification_meta, verify_script


def verification_context(tree, host, runtime, output, *, built_from_tree):
    """Fingerprint the mathematical sources, original sequents and checker for resumed runs."""
    digests = {}
    def record(key, path):
        stat = path.stat()
        identity = (stat.st_dev, stat.st_ino, stat.st_size, stat.st_mtime_ns)
        if identity not in digests:
            digests[identity] = sha256(path.read_bytes()).hexdigest()
        entries.append((key, digests[identity]))

    entries = []
    roots = [('tree', tree), ('checker', runtime/'miz3')]
    if not built_from_tree:
        roots.append(('stock', host))
    for scope, root in roots:
        for directory, dirs, files in os.walk(root):
            at = Path(directory)
            dirs[:] = [d for d in dirs if d not in ('.git', '__pycache__', '.corpus-inputs')
                       and at/d != output and (at/d != tree/'miz3-reference' or scope != 'tree')]
            for name in files:
                path = at/name
                if path.suffix in ('.ml', '.mli', '.hl', '.cmo', '.cma') or name == 'ocaml-hol':
                    record(scope+'/'+str(path.relative_to(root)), path)
    ref = tree/'miz3-reference'
    required = [ref/name for name in ('revision.txt', 'correspondence.jsonl', 'original-sequents.zip')]
    if built_from_tree:
        required.append(ref/'bootstrap.zip')
    required.extend(p for p in (ref/'prerequisites').rglob('*') if p.is_file())
    for p in required:
        record('reference/'+str(p.relative_to(ref)), p)
    return sha256(json.dumps(sorted(entries)).encode()).hexdigest()


def verify_files(args):
    tree=args.tree.resolve()
    reference=tree/'miz3-reference'
    rows=[json.loads(line) for line in (reference/'correspondence.jsonl').read_text().splitlines()]
    targets={r['file'] for r in rows if '/' in r['file']}
    if args.file:
        missing=set(args.file)-targets
        if missing: raise ValueError(f'No embedded extension proofs in {sorted(missing)}')
        targets=set(args.file)
    roots={}
    for path in args.profile_archive:
        with ZipFile(path) as z:
            for n in z.namelist():
                if not n.endswith('profile.json'):continue
                prefix=n.removesuffix('profile.json')
                if prefix+'loaded.tsv' not in z.namelist():continue
                profile=json.loads(z.read(n))
                entries=profile.get('inline_roots',profile['roots'])
                if not entries:continue
                loaded=z.read(prefix+'loaded.tsv').decode().splitlines()
                for f in loaded:
                    # Prefer the source's own entry, otherwise the smallest
                    # observed upstream development which actually loads it.
                    score=(entries!=[f],len(loaded),len(entries),tuple(entries))
                    if f not in roots or score<roots[f][0]:roots[f]=(score,entries)
    output=args.out.resolve()
    output.mkdir(parents=True,exist_ok=True)
    with tempfile.TemporaryDirectory(prefix='inline-bootstrap-') as temporary:
        host=args.host.resolve() if args.host else bootstrap(tree,temporary)
        if not (host/'ocaml-hol').is_file():raise ValueError('Provide a built HOL Light host or build the release')
        runtime = args.runtime.resolve() if args.runtime else tree
        context = verification_context(tree,host,runtime,output,built_from_tree=args.host is None)
        helper=DeferredHOL(lambda: WarmHOL(host,output,False))
        def file_work(f):
            return output/('file-'+sha256(f.encode()).hexdigest()[:20])

        def execute(work,entries,files):
            work.mkdir(exist_ok=True)
            for name in ('verified.ok','verified.timeout','returned-files.tsv','embedded.tsv','runtime.tsv'):
                (work/name).unlink(missing_ok=True)
            verification_meta(tree,reference,work,entries,files)
            with tempfile.TemporaryDirectory(prefix='source-view-',dir=work) as view:
                script=verify_script(tree,reference,work,entries,files,runtime=runtime,stock=host,view_root=Path(view))
                job=helper.start(work,script,'verified')
                ok=helper.wait(job,loading=work/'verified.ok',load_seconds=args.seconds)
            if ok:
                (work/'context.sha256').write_text(context+'\n')
            (work/'expected.bin').unlink(missing_ok=True)
            return 'checked' if ok else ('timeout' if (work/'verified.timeout').exists() else 'failed')

        def run_group(item):
            loads,files=item
            entries=list(loads)
            statuses={}
            if len(files)>1:
                # The ordered original loader and all obligations are identical
                # to separate invocations. Check them in one fresh HOL fork.
                group=output/('driver-'+sha256(json.dumps([entries,files]).encode()).hexdigest()[:20])
                group_status=execute(group,entries,files)
                hashes=json.loads((group/'verification.json').read_text())['files']
                complete=set(files) if group_status=='checked' else returned_source_files(group,hashes)
                if complete:
                    with (group/'embedded.tsv').open() as report:
                        seen={r.removesuffix('\tchecked\n') for r in report if r.endswith('\tchecked\n')}
                    for f in sorted(complete):
                        work=file_work(f);work.mkdir(exist_ok=True)
                        if sha256((tree/f).read_bytes()).hexdigest()!=hashes[f]:
                            raise ValueError('Source changed during grouped check: '+f)
                        ids=expected[f]
                        if any(i not in seen for i in ids):
                            raise ValueError('Missing grouped source proof in '+f)
                        verification_meta(tree,reference,work,entries,[f])
                        (work/'embedded.tsv').write_text(''.join(i+'\tchecked\n' for i in ids))
                        shutil.copyfile(group/'runtime.tsv',work/'runtime.tsv')
                        returned=work/'returned-files.tsv'
                        returned.unlink(missing_ok=True)
                        if group_status!='checked':
                            returned.write_text(f+'\t'+hashes[f]+'\n')
                            meta=work/'verification.json'
                            provenance=json.loads(meta.read_text())
                            provenance['interrupted_driver']=group.name
                            meta.write_text(json.dumps(provenance,indent=2)+'\n')
                        (work/'shared-load.txt').write_text(group.name+'\n')
                        (work/'context.sha256').write_text(context+'\n')
                        (work/'verified.ok').touch()
                        statuses[f]='checked'
            # A driver may omit a file in a different load context. Preserve
            # the individual outcome of each requested file in that case.
            for f in files:
                if f in statuses:continue
                work=file_work(f);(work/'shared-load.txt').unlink(missing_ok=True)
                statuses[f]=execute(work,entries,[f])
            return statuses

        expected={f:[] for f in targets}
        for row in rows:
            if row['file'] in expected:expected[row['file']].append(row['selector'])
        groups={};results={}
        for f in sorted(targets):
            work=file_work(f);loads=roots[f][1] if f in roots else [f]
            if (work/'verified.ok').exists():
                spec=json.loads((work/'verification.json').read_text())
                stamp=work/'context.sha256'
                checked=work/'embedded.tsv'
                if (stamp.is_file() and stamp.read_text().strip()==context and
                        spec['loads']==loads and spec['files'].get(f)==sha256((tree/f).read_bytes()).hexdigest() and
                        checked.is_file() and {i+'\tchecked' for i in expected[f]} <= set(checked.read_text().splitlines())):
                    results[f]='checked'
                    continue
                (work/'verified.ok').unlink()
            groups.setdefault(tuple(loads),[]).append(f)
        try:
            with ThreadPoolExecutor(max_workers=args.jobs) as pool:
                for statuses in pool.map(run_group,groups.items()):
                    results.update(statuses)
                    for f,status in statuses.items():print(f'{f} {status}',flush=True)
        finally:
            helper.close()
    (output/'summary.json').write_text(json.dumps(results,indent=2)+'\n')
    return all(value=='checked' for value in results.values())


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--tree',type=Path,default=Path(__file__).resolve().parents[1])
    p.add_argument('--host',type=Path,help='built stock HOL Light at the source revision')
    p.add_argument('--runtime',type=Path,help='patched checker checkout when verifying a sparse staging tree')
    p.add_argument('--out',type=Path,required=True)
    p.add_argument('--file',action='append',default=[])
    p.add_argument('--profile-archive',type=Path,action='append',default=[])
    p.add_argument('--jobs',type=int,default=2)
    p.add_argument('--seconds',type=int,default=1800)
    args=p.parse_args()
    if args.jobs<1 or args.seconds<1:p.error('jobs and seconds must be positive')
    raise SystemExit(0 if verify_files(args) else 1)

#!/usr/bin/env python3
"""Load rewritten extension files in independent forks of a stock HOL Light core."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
from pathlib import Path
import tempfile
from zipfile import ZipFile

from hol_miz3_worker import WarmHOL
from verify_miz3_sources import bootstrap, verification_meta, verify_script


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
        helper=WarmHOL(host,output,False)
        def run(f):
            entries=roots[f][1] if f in roots else [f]
            work=output/('file-'+sha256(f.encode()).hexdigest()[:20])
            work.mkdir(exist_ok=True)
            spec=work/'verification.json'
            if (work/'verified.ok').is_file():
                if json.loads(spec.read_text())['files'].get(f)==sha256((tree/f).read_bytes()).hexdigest():
                    return f,'checked'
                raise ValueError(f'Source changed since successful check of {f}. Choose a new output directory.')
            verification_meta(tree,reference,work,entries,[f])
            runtime=args.runtime.resolve() if args.runtime else tree
            script=verify_script(tree,reference,work,entries,[f],runtime=runtime,stock=host)
            job=helper.start(work,script,'verified')
            ok=helper.wait(job,loading=work/'verified.ok',load_seconds=args.seconds)
            (work/'expected.bin').unlink(missing_ok=True)
            status='checked' if ok else ('timeout' if (work/'verified.timeout').exists() else 'failed')
            print(f'{f} {status}',flush=True)
            return f,status
        try:
            with ThreadPoolExecutor(max_workers=args.jobs) as pool:
                results=dict(pool.map(run,sorted(targets)))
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

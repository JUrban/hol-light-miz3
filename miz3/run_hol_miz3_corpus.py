#!/usr/bin/env python3
"""Run native Miz3 on upstream test loads and supplemental HOL source files."""
import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from threading import Lock
from collections import Counter
import hashlib
import gzip
import fcntl
import json
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
from zipfile import ZipFile, ZIP_DEFLATED

from hol_miz3_worker import DeferredHOL, WarmHOL, runtime_snapshot
from run_hol_miz3 import archive_runtime, core_loads, has_proofs_to_check, ml_string, phrase_prefixes, source_simplifier_setup, source_window


def ml_list(items):
    return '['+';'.join(map(ml_string,items))+']'

def trace_source_loads(load, root, tracked, receipt):
    """Observe successful HOL loader calls, including drivers with no theorem-valued bindings."""
    return ('''let miz3_tracked_sources =
      let ch = Stdlib.open_in TRACKED in
      Fun.protect ~finally:(fun () -> close_in ch) (fun () ->
        let files = Hashtbl.create 1024 in
        (* A frozen worker can reach the pinned source through a directory
           symlink. Index the actual file for each tracked repository name. *)
        (try while true do
           let name=input_line ch in
           try Hashtbl.add files (Unix.realpath (Filename.concat ROOT name)) name
           with Unix.Unix_error _ | Sys_error _ -> ()
         done with End_of_file -> ()); files);;
let miz3_loaded_sources = ref [];;
let miz3_previous_loader = !Hol_loader.file_loader;;
Hol_loader.file_loader := (fun file ->
    let ok = miz3_previous_loader file in
    if ok then (try
      let path = Unix.realpath file in
      (match Hashtbl.find_all miz3_tracked_sources path with
       | [name] when Unix.realpath (Filename.concat ROOT name)=path ->
           miz3_loaded_sources := (name,Digest.to_hex (Digest.file path)) :: !miz3_loaded_sources
       | _ -> ())
    with Unix.Unix_error _ | Sys_error _ -> ()); ok);;
'''.replace('TRACKED',ml_string(tracked)).replace('ROOT',ml_string(str(root)+'/')) + load +
            '''Hol_loader.file_loader := miz3_previous_loader;;
let miz3_load_receipts = List.sort_uniq compare !miz3_loaded_sources;;
let () = let ch = open_out RECEIPT in
  Fun.protect ~finally:(fun () -> close_out ch) (fun () ->
    List.iter (fun (name,digest) -> Printf.fprintf ch "%s\\t%s\\n" name digest) miz3_load_receipts);;
'''.replace('RECEIPT',ml_string(receipt)))


def implementation_profile(name):
    if not name.startswith('source/'):
        return None
    f=name.removeprefix('source/')
    group=f.split('/')[0]
    if group in ('pa_j','update_database','mcp','Proofrecording','ProofTrace'):
        return 'HOL implementation or alternate kernel'
    if group=='TacticTrace' and not f.startswith('TacticTrace/examples/'):
        return 'separate upstream test or trace driver'
    if group=='miz3' and not f.startswith('miz3/Samples/'):
        return 'Miz3 implementation or test driver'
    return None


def upstream_plan(root, *, closures=None):
    rules = (root/'holtest.mk').read_text().replace('\\\n',' ')
    tracked = subprocess.check_output(['git','-C',root,'ls-files','*.ml','*.hl'],text=True).splitlines()
    sources = set(tracked)
    deps = {f:[x for x in re.findall(r'^\s*(?:needs|loads|loadt)\s+"([^"]+)"', (root/f).read_text(errors='replace'),re.M) if x in sources] for f in sources}
    def dependencies(roots):
        seen = set()
        def visit(f):
            if f in seen or f not in sources: return
            seen.add(f)
            for x in deps[f]: visit(x)
        for f in roots: visit(f)
        return seen
    plan = {}
    for group in ('STANDALONE_EXAMPLES','EXTENDED_EXAMPLES','GREAT_100_THEOREMS'):
        for name in re.search('^'+group+r'\s*:=([^\n]*)',rules,re.M)[1].split():
            recipe = re.search(r'^\$\(LOGDIR\)/'+re.escape(name)+r'\.ready:(.*?)(?=^\S|\Z)',rules,re.M|re.S)
            roots = re.findall(r"echo\s+'loadt\s+\"([^\"]+)\"",recipe[1]) if recipe else [name+'.ml']
            # The pinned makefile calls this example by its former path.
            if roots==['Library/apery.ml'] and roots[0] not in sources and 'Examples/apery.ml' in sources:
                roots=['Examples/apery.ml']
            plan[name]=roots
    # Some source trees need their own OCaml driver. Keep them in the inventory;
    # upstream's test roots take precedence over a standalone supplemental load.
    for f in tracked:
        if '/' in f and f not in {x for xs in plan.values() for x in xs}:
            plan['source/'+f] = [f]
    # The Cadical integration test calls an external solver. Its original
    # support loader can also be inventoried in an ordinary HOL session.
    cadical_loader = 'Cadical/make.ml'
    if plan.get('Cadical/make-test', [])[:1] == [cadical_loader]:
        plan['source/'+cadical_loader] = [cadical_loader]
    # These optional articles use theorem names, syntax or tactics created by
    # their development's load script. The driver does not load the article.
    # GL/tests starts with Rule_gl from GL/decid. Arithmetic/pa uses the
    # semantics and arithmetic syntax installed by Arithmetic/fol.
    for driver,article in [('Rqe/make.ml','Rqe/examples.ml'),
                           ('GL/make.ml','GL/tests.ml'),
                           ('Arithmetic/make.ml','Arithmetic/pa.ml')]:
        profile='source/'+article
        if profile in plan:
            plan[profile]=[driver,article]
    files_by_profile={name:dependencies(roots) for name,roots in plan.items()}
    if closures is not None:closures.update(files_by_profile)
    sizes={f:(root/f).stat().st_size for f in sources}
    return dict(sorted(plan.items(),key=lambda x:(x[0].startswith('source/'),sum(sizes[f] for f in files_by_profile[x[0]]),x[0]))),tracked


def source_batches(ids, size, spans):
    """Keep projected results of one original expression in the same release batch."""
    if size<1:raise ValueError('A source batch needs a positive size')
    expressions={}
    for row in spans:
        if len(row)==9:
            selector='@binding:'+':'.join(row[:4])
            expressions[selector]=(row[0],row[4],row[5])
    keys=[expressions.get(i.rsplit(':',1)[0],i) for i in ids]
    last={key:index+1 for index,key in enumerate(keys)}
    start=0
    while start<len(ids):
        end=min(start+size,len(ids))
        position=start
        while position<end:
            end=max(end,last[keys[position]])
            position+=1
        yield start,ids[start:end]
        start=end


def archive_profile(directory, archive):
    complete = (directory/'original.ok').is_file() or (
        (directory/'proofs/results.tsv').is_file() and not (directory/'interruption.json').is_file())
    with ZipFile(archive.with_suffix('.partial'),'w',ZIP_DEFLATED,compresslevel=5) as z:
        for f in directory.rglob('*'):
            if not f.is_file() or f.name in ('known.tsv','original.ml','independent.ml'):
                continue
            if f.name.endswith(('.pid','.tmp')) or (f.name.endswith('.ok') and f.name not in ('original-loaded.ok','independent-loaded.ok')):
                continue
            if 'disk.tsv.parts' in f.parts and (directory/'disk.tsv').is_file() and not (directory/'reader-interruption.json').is_file():
                continue
            if complete and f.parent.name=='proofs' and re.fullmatch(r'[a-f0-9]{32}\.tsv',f.name):
                continue
            if f.parent.name=='proofs' and re.fullmatch(r'[a-f0-9]{32}\.diagnostic\.gz',f.name):
                original=f.with_suffix('')
                if not original.exists():
                    z.writestr(str(original.relative_to(directory)),gzip.decompress(f.read_bytes()))
                continue
            z.write(f,f.relative_to(directory))
    with ZipFile(archive.with_suffix('.partial')) as z:
        if z.testzip() is not None: raise ValueError(f'Corrupt archive for {directory}')
    archive.with_suffix('.partial').replace(archive)


def start_reader_receipts(directory):
    """Keep receipts from previous attempts out of a newly launched reader."""
    names = ('disk.tsv', 'disk.tsv.parts', 'independent-loaded.ok', 'reader-interruption.json', 'independent.exit.json')
    previous = [directory/name for name in names if (directory/name).exists()]
    if previous:
        history = Path(tempfile.mkdtemp(prefix='previous-reader-', dir=directory))
        for path in previous:
            path.rename(history/path.name)


def recovered_reader_rows(proofs, parts, inventory):
    rows = (proofs/'checked.tsv').read_text().splitlines()
    report, checked = {}, set()
    for row in rows:
        ident, produced, _, dependencies = row.split('\t')
        if produced != 'checked' or ident in report:
            raise ValueError(f'Invalid producer manifest at {ident}')
        key = hashlib.md5(ident.encode()).hexdigest()
        part = parts/key
        status = 'interrupted before independent receipt'
        if part.is_file():
            fields = part.read_bytes().split(b'\t')
            if len(fields) == 2 and fields[0] == ident.encode() and re.fullmatch(rb'[^\r\n\t]+\n', fields[1]):
                try:
                    status = fields[1][:-1].decode()
                except UnicodeDecodeError:
                    status = 'invalid independent receipt'
            else:
                status = 'invalid independent receipt'
        if status == 'checked':
            seq = proofs/(key+'.sequent')
            if ident not in inventory or not seq.is_file() or not (proofs/(key+'.miz')).is_file():
                status = 'missing original inventory or proof'
            elif hashlib.md5(seq.read_bytes()).hexdigest() != inventory[ident]:
                raise ValueError(f'Original sequent differs at {ident}')
            elif any(dep not in checked for dep in filter(None,dependencies.split('|'))):
                status = 'missing independently checked prerequisite'
            else:
                checked.add(ident)
        report[ident] = status
    return report


def recover_reader(directory):
    """Finish an interrupted ordinary disk report from its atomic proof receipts."""
    if not (directory/'independent-loaded.ok').is_file():
        return False
    if not (directory/'original.ok').is_file():
        if not ((directory/'original-loaded.ok').is_file() and (directory/'interruption.json').is_file()
                and (directory/'proofs/results.tsv').is_file() and has_proofs_to_check(directory)):
            return False
    proofs = directory/'proofs'
    inventory = dict(row.split('\t') for row in (directory/'inventory.tsv').read_text().splitlines())
    report = recovered_reader_rows(proofs, directory/'disk.tsv.parts', inventory)
    details = dict(producer_rows=len(report), statuses=dict(Counter(report.values())),
                   producer_manifest_sha256=hashlib.sha256((proofs/'checked.tsv').read_bytes()).hexdigest())
    (directory/'reader-interruption.json').write_text(json.dumps(details,indent=2)+'\n')
    temp = directory/'disk.tsv.tmp'
    temp.write_text(''.join(i+'\t'+status+'\n' for i,status in report.items()))
    temp.replace(directory/'disk.tsv')
    return True


def checkpoint_reader(directory, out):
    """Seal the dependency-closed part already checked by a running independent reader."""
    proofs=directory/'proofs'
    # Original source loading, production and text writing must have finished.
    # An ordinary reader commits each result with rename after the kernel comparison.
    if not (directory/'original.ok').is_file() or not (directory/'independent-loaded.ok').is_file():
        raise ValueError(f'Original production and independent theory loading must finish first: {directory}')
    meta=json.loads((directory/'profile.json').read_text())
    manifest=(proofs/'checked.tsv').read_bytes()
    inventory=dict(row.split('\t') for row in (directory/'inventory.tsv').read_text().splitlines())
    rows=[row.split('\t') for row in manifest.decode().splitlines()]
    available={}
    for row in rows:
        ident,state,_,_=row
        key=hashlib.md5(ident.encode()).hexdigest()
        if state!='checked' or ident in available:raise ValueError(f'Invalid producer manifest: {ident}')
        part=directory/'disk.tsv.parts'/key
        if not part.is_file() or part.read_text()!=ident+'\tchecked\n':continue
        sequent=proofs/(key+'.sequent')
        if ident not in inventory or not sequent.is_file() or not (proofs/(key+'.miz')).is_file():continue
        raw=sequent.read_bytes()
        if hashlib.md5(raw).hexdigest()!=inventory[ident]:raise ValueError(f'Sequent changed: {ident}')
        available[ident]=key
    # Producer order is topological. A checked consumer can have a dependency
    # outside this particular snapshot, including a source-position native proof.
    kept={}
    for row in rows:
        ident,_,_,deps=row
        if ident in available and all(dep in kept for dep in filter(None,deps.split('|'))):
            kept[ident]=row
    if not kept:return 0
    receipt=(directory/'toolchain-runtime.tsv').read_bytes()
    key=hashlib.sha256(json.dumps(meta,sort_keys=True).encode()+receipt+manifest).hexdigest()[:20]
    folder=out/'archives';folder.mkdir(parents=True,exist_ok=True)
    target=folder/(key+'.zip')
    with (out/(key+'.lock')).open('a') as lock:
        fcntl.flock(lock,fcntl.LOCK_EX)
        if target.is_file():
            with ZipFile(target) as old:
                earlier=set(dict(row.split('\t') for row in read_rows(old,'disk.tsv')))
                if not earlier<=kept.keys():raise ValueError('Reader checkpoint would lose verified receipts')
                for ident in earlier:
                    base=available[ident]
                    suffixes=['.miz','.sequent']
                    if 'proofs/'+base+'.exported.tsv' in old.NameToInfo:
                        suffixes.append('.exported.tsv')
                    for suffix in suffixes:
                        if old.read('proofs/'+base+suffix)!=(proofs/(base+suffix)).read_bytes():
                            raise ValueError(f'Previously checked file changed: {ident}{suffix}')
            if earlier==kept.keys():return len(kept)
        with tempfile.TemporaryDirectory(dir=folder) as temp:
            path=Path(temp)/target.name
            with ZipFile(path,'w',ZIP_DEFLATED,compresslevel=5) as z:
                selected=dict(meta,scope='selected bindings',selected_bindings=len(kept),
                              reader_checkpoint=True,producer_manifest_sha256=hashlib.sha256(manifest).hexdigest())
                selected.pop('complete_source_inventory',None)
                selected.pop('complete_source_inventories',None)
                z.writestr('profile.json',json.dumps(selected)+'\n')
                z.writestr('status.txt','checked\n')
                z.writestr('toolchain-runtime.tsv',receipt)
                for name in ['reader-toolchain-runtime.tsv','load-trace.tsv']:
                    if (directory/name).is_file():z.write(directory/name,name)
                z.writestr('loaded.tsv',''.join(f+'\n' for f in sorted({i.split(':')[1] for i in kept})))
                z.writestr('inventory.tsv',''.join(i+'\t'+inventory[i]+'\n' for i in kept))
                z.writestr('disk.tsv',''.join(i+'\tchecked\n' for i in kept))
                checked=''.join('\t'.join(row)+'\n' for row in kept.values())
                for name in ['checked.tsv','results.tsv']:z.writestr('proofs/'+name,checked)
                for ident,row in kept.items():
                    base=available[ident]
                    suffixes=['.miz','.sequent']+(['.rule'] if 'UNDISCH' in row[2].split(',') else [])
                    if (proofs/(base+'.exported.tsv')).is_file():
                        suffixes.append('.exported.tsv')
                    for suffix in suffixes:z.write(proofs/(base+suffix),'proofs/'+base+suffix)
            with ZipFile(path) as z:
                if z.testzip() is not None:raise ValueError('Invalid native reader checkpoint')
            path.replace(target)
    return len(kept)


def read_rows(z,name):
    return z.read(name).decode().splitlines()


def inventoried_sources(meta, loaded):
    """Files for which this attempt enumerated all observed theorem bindings."""
    truncated={file for file,receipt in meta.get('ordinary_source_prefixes',{}).items()
               if receipt['prefix_sha256']!=receipt['original_sha256']}
    observed=set(loaded)-truncated
    if meta.get('scope')=='selected bindings' or meta.get('resumed_proof_from'):
        files=set(meta.get('complete_source_inventories',()))
        if file:=meta.get('complete_source_inventory'):
            files.add(file)
        return files.intersection(observed)
    return observed

PRESENTATION_SOURCES = (
    'miz3_readable.ml', 'miz3_readable_list.ml', 'miz3_of_hol_input.ml',
    'miz3_of_hol.ml', 'miz3.ml', 'miz3_hol_driver.ml', 'miz3_hol_history.ml',
    'miz3_parse_scope.ml', 'miz3_source_scope.ml', 'miz3_binding_log.ml',
)


def same_presentation_runtime(z, members, prefix, current):
    receipt = prefix+'toolchain-runtime.tsv'
    run = prefix+'run.json'
    if receipt in members:
        recorded = dict(row.split('\t',1) for row in read_rows(z,receipt))
    elif run in members:
        recorded = json.loads(z.read(run)).get('runtime_sha256',{})
    else:
        return False
    return all(recorded.get(name)==digest for name,digest in current.items())


def rendered_presentation(info, current):
    flags=info.split(',')
    return 'upstream-miz3' in flags or (current and any(f.startswith('readable-') for f in flags))


def learn(z,known,reached):
    if 'disk.tsv' not in z.namelist(): return
    results={r.split('\t',1)[0]:r.split('\t')[1] for r in read_rows(z,'proofs/results.tsv')}
    disk=dict(r.split('\t',1) for r in read_rows(z,'disk.tsv'))
    inventory=read_rows(z,'inventory.tsv')
    for row in inventory:
        i=row.split('\t',1)[0]
        if results.get(i)=='declaration' or (results.get(i)=='checked' and disk.get(i)=='checked'): known.add(row)
    complete=inventoried_sources(json.loads(z.read('profile.json')),read_rows(z,'loaded.tsv'))
    missing={row.split(':')[1] for row in inventory if row not in known}
    reached.update(complete-missing)


def recover_partial_producer(directory):
    """Index atomic receipts from an interrupted, fully observed original load."""
    proofs = directory/'proofs'
    inventory = directory/'inventory.tsv'
    if not ((directory/'original-loaded.ok').is_file() and inventory.is_file() and proofs.is_dir()):
        return False
    observed = dict(line.split('\t',1) for line in inventory.read_text().splitlines())
    rows, skipped = {}, {}
    for path in proofs.glob('*.tsv'):
        if not re.fullmatch(r'[a-f0-9]{32}',path.stem):
            continue
        fields = path.read_text().removesuffix('\n').split('\t')
        if len(fields)!=4 or hashlib.md5(fields[0].encode()).hexdigest()!=path.stem:
            skipped[path.name]='malformed receipt'
            continue
        ident, status, _, deps = fields
        if status!='declaration':
            sequent = path.with_suffix('.sequent')
            if not sequent.is_file() or (ident in observed and
                    hashlib.md5(sequent.read_bytes()).hexdigest()!=observed[ident]):
                skipped[ident]='missing or mismatched original sequent'
                continue
        if status=='checked' and not path.with_suffix('.miz').is_file():
            skipped[ident]='missing written proof'
            continue
        rows[ident]=fields
    # Original receipts may include dependencies outside this profile's selected
    # inventory. Keep each of those before its consumers, as in the full index.
    ordered, accepted, visiting = [], set(), set()
    def append(ident):
        if ident in accepted: return True
        if ident in visiting or ident not in rows or ident in skipped: return False
        fields = rows[ident]
        visiting.add(ident)
        if fields[1]=='checked' and any(rows.get(dep,[None,None])[1]!='checked' or not append(dep)
                                       for dep in filter(None,fields[3].split('|'))):
            skipped[ident]='incomplete historical proof prerequisite'
        visiting.remove(ident)
        if ident in skipped: return False
        accepted.add(ident)
        ordered.append(fields)
        return True
    for ident in observed:
        append(ident)
    evidence = {'observed':len(observed),'receipts':len(rows),'indexed':len(ordered),
                'skipped':skipped,'reason':'producer interrupted after original HOL source load'}
    (directory/'interruption.json').write_text(json.dumps(evidence,sort_keys=True)+'\n')
    if not ordered: return False
    for name, entries in [('results.tsv',ordered),('checked.tsv',[r for r in ordered if r[1]=='checked'])]:
        tmp=proofs/(name+'.tmp')
        tmp.write_text(''.join('\t'.join(r)+'\n' for r in entries))
        tmp.replace(proofs/name)
    return True


def run(args, *, workers=None, after_profiles=None, after_profile=None):
    from miz3_native_positions import GEOMETRY_DRIVER, NATIVE_SUITE, TIMED_SAMPLES, native_reader, native_source, suite_budgets, suite_timing_setup, timing_setup
    root=args.root.resolve(); out=args.out.resolve(); out.mkdir(parents=True,exist_ok=True)
    closures={}
    profiles,tracked=upstream_plan(root,closures=closures)
    core_files=list(dict.fromkeys(getattr(args,'core_file',[])))
    if core_files:
        allowed=core_loads(root)
        for file in core_files:
            if file not in allowed:raise ValueError(f'Not an observed HOL bootstrap source: {file}')
        if workers is not None or getattr(args,'shared_first_need',None):
            raise ValueError('Core source capture uses its own observed HOL bootstrap')
    if args.profile or core_files:
        profiles={n:profiles[n] for n in args.profile}
    for file in core_files:
        profiles['core/'+file]=[file]
        closures['core/'+file]={file}
    if args.plan_only:
        print(json.dumps(profiles,indent=2)); return
    local_sites={}
    root_files={f for paths in profiles.values() for f in paths}
    entry_only=getattr(args,'entry_bindings_only',False)
    directories=sorted(set(getattr(args,'include_binding_directory',())))
    if directories and not entry_only:
        raise ValueError('--include-binding-directory requires --entry-bindings-only')
    extra_sources=set()
    for directory in directories:
        matched={file for file in tracked if file.startswith(directory+'/')}
        if not matched:
            raise ValueError('No pinned sources in binding directory: '+directory)
        extra_sources.update(matched)
    selection_scope = {name: set(roots) | (extra_sources if len(profiles)==1 else
                                          extra_sources & closures[name])
                       for name,roots in profiles.items()}
    selectable = set().union(*selection_scope.values())
    through=getattr(args,'through_binding',None)
    window=getattr(args,'source_window',None)
    prefixes={}
    prefix_receipt={}
    if through or window:
        if not entry_only or len(profiles)!=1 or len(root_files)!=1 or workers is not None:
            raise ValueError('A source prefix requires one entry-only profile in isolated HOL workers')
        driver,=root_files
        if through:
            prefixes=phrase_prefixes(root,driver,through,args.spans,via=args.prefix_via)
            target=through.split(':')[1]
            extra_sources.add(target)
            selectable.add(target)
            selection_scope[next(iter(profiles))].add(target)
        else:
            prefixes={driver:source_window((root/driver).read_bytes(), *window)}
        pin=subprocess.check_output(['git','-C',root,'rev-parse','HEAD'],text=True).strip()
        for file,data in prefixes.items():
            original=(root/file).read_bytes()
            if original!=subprocess.check_output(['git','-C',root,'show',pin+':'+file]):
                raise ValueError('Source prefix differs from the original checkout: '+file)
            prefix_receipt[file]=dict(bytes=len(data),prefix_sha256=hashlib.sha256(data).hexdigest(),
                                      original_sha256=hashlib.sha256(original).hexdigest())
            if window:
                prefix_receipt[file]['original_window']=window
    selected_by_file={}
    requested=sorted(set(getattr(args,'binding',[])))
    if requested:
        if not entry_only:
            raise ValueError('Exact bindings require entry-only profiles')
        for ident in requested:
            match=re.fullmatch(r'@binding:([^:]+):[0-9]+:[0-9]+:[^:]+:[0-9]+',ident)
            if not match or match[1] not in selectable:
                raise ValueError('Binding outside the requested original source scope: '+ident)
            selected_by_file.setdefault(match[1],[]).append(ident)
        if any(not files.intersection(selected_by_file) for files in selection_scope.values()):
            raise ValueError('Each requested profile must include a selected binding')
    for spec in getattr(args,'local_site',[]):
        file,colon,offset=spec.rpartition(':')
        if not colon or not offset.isdecimal() or file not in selectable:
            raise ValueError(f'Local site must name a selected source file and original byte offset: {spec}')
        local_sites.setdefault(file,set()).add(int(offset))
    (out/'plan.json').write_text(json.dumps(profiles,indent=2)+'\n')
    (out/'tracked-sources.txt').write_text(''.join(f+'\n' for f in tracked))
    archives=out/'archives'; archives.mkdir(exist_ok=True)
    known=set(); reached=set()
    refresh=getattr(args,'refresh_presentations',False)
    prefer_original=getattr(args,'prefer_original_tactic',False)
    def same_tactic_preference(archive, member):
        present=member in archive.NameToInfo
        return (present and bool(json.loads(archive.read(member)).get('prefer_original_tactic')))==prefer_original

    # Hash the same bytes the two ordinary workers will load. A seed can
    # already have a structured proof from an older, more verbose exporter.
    runtime_dir = getattr(args, 'runtime_dir', None)
    if runtime_dir is not None:
        if workers is not None or not runtime_dir.is_dir():
            raise ValueError('A frozen runtime directory requires isolated HOL workers')
        runtime = runtime_snapshot(root, runtime_dir)
        if not runtime:
            raise ValueError('The frozen runtime directory contains no Miz3 modules')
    else:
        runtime = runtime_snapshot(root) if refresh or workers is None else None
    renderer=''
    if refresh:
        digests={name:hashlib.sha256(runtime[name]).hexdigest() for name in PRESENTATION_SOURCES}
        renderer=hashlib.sha256(json.dumps(digests,sort_keys=True).encode()).hexdigest()
    for seed in args.seed:
        with ZipFile(seed) as z:
            members=set(z.namelist())
            for item in sorted(members):
                if not item.endswith('proofs/checked.tsv'): continue
                prefix=item.removesuffix('proofs/checked.tsv')
                if prefix+'disk.tsv' not in members: continue
                if not same_tactic_preference(z,prefix+'profile.json'):continue
                disk=dict(r.split('\t',1) for r in read_rows(z,prefix+'disk.tsv'))
                current=refresh and same_presentation_runtime(z,members,prefix,digests)
                for row in read_rows(z,item):
                    fields=row.split('\t',3)
                    i=fields[0]; info=fields[2] if len(fields)>2 else ''
                    if refresh and not rendered_presentation(info,current):continue
                    key=hashlib.md5(i.encode()).hexdigest()
                    if disk.get(i)=='checked':
                        seq=z.read(prefix+'proofs/'+key+'.sequent')
                        known.add(i+'\t'+hashlib.md5(seq).hexdigest())
                if prefix+'inventory.tsv' in members and prefix+'proofs/results.tsv' in members:
                    declarations={row.split('\t',1)[0] for row in read_rows(z,prefix+'proofs/results.tsv')
                                  if row.split('\t')[1]=='declaration'}
                    known.update(row for row in read_rows(z,prefix+'inventory.tsv')
                                 if row.split('\t',1)[0] in declarations)
    for archive in sorted(archives.glob('*.zip')):
        with ZipFile(archive) as z:
            if not same_tactic_preference(z,'profile.json'):continue
            if refresh and json.loads(z.read('profile.json')).get('presentation_renderer')!=renderer:
                continue
            learn(z,known,reached)
    # Each HOL child reads this file after its original sources finish loading.
    # A newly sealed independent result can be reused by an in-flight load.
    knownfile=out/'known-bindings.tsv'
    def publish_known():
        temporary=knownfile.with_suffix('.tmp')
        temporary.write_text(''.join(row+'\n' for row in known))
        temporary.replace(knownfile)
    publish_known()
    shared=getattr(args,'shared_first_need',None)
    follow=getattr(args,'follow_first_needs',False)
    if follow and not shared:
        raise ValueError('--follow-first-needs requires --shared-first-need')
    if entry_only and (not profiles or any(not roots for roots in profiles.values())):
        raise ValueError('Entry-only export requires an entry file in every selected profile')
    common_parent=getattr(args,'ordinary_shared_parent',False)
    window_context=getattr(args,'source_window_context',None)
    if window_context:
        if not (window and shared and common_parent and window_context in tracked
                and window_context not in root_files):
            raise ValueError('A source window context requires a separate pinned source and a shared ordinary parent')
        context_contents=(root/window_context).read_bytes()
        if context_contents!=subprocess.check_output(['git','show',pin+':'+window_context],cwd=root):
            raise ValueError('Source window context differs from the original checkout: '+window_context)
        context_receipt=dict(file=window_context,sha256=hashlib.sha256(context_contents).hexdigest())
    if after_profile is not None and (not common_parent or args.profiles_at_once != 1):
        raise ValueError('Between-profile checking requires sequential profiles on a common ordinary parent')
    if after_profiles is not None and not common_parent:
        raise ValueError('Post-import source checking needs a common ordinary parent')
    tail=list(getattr(args,'additional_shared_need',[]))
    if tail and (not shared or follow or any(f not in tracked for f in tail)):
        raise ValueError('Additional shared needs require tracked sources and a direct shared first need')
    if common_parent and (not entry_only or core_files):
        raise ValueError('A common ordinary parent requires entry-only profiles outside the core bootstrap')
    private_sources=sorted(set(getattr(args,'private_module_source',())))
    if set(private_sources)-root_files-extra_sources:
        raise ValueError('Private module sources must be entries or belong to an included binding directory')
    if shared:
        if not args.profile or shared not in tracked or workers is not None:
            raise ValueError('A shared first need requires explicit profiles, a tracked source and isolated HOL servers')
        for name,roots in profiles.items():
            if not roots or any(file.startswith(('miz3/','Mizarlight/','RichterHilbertAxiomGeometry/miz3/'))
                    or file in ('Boyer_Moore/make.ml','Examples/mizar.ml','Unity/make.ml','Arithmetic/make.ml','Complex/make.ml')
                    for file in roots):
                raise ValueError('This profile has separate startup commands: '+name)
    def preparation(role, checkpoint=False):
        if not shared:return ''
        files=[window_context] if window_context else sorted({roots[0] for roots in profiles.values()})
        receipt='@DMTCP_RECEIPT@' if checkpoint else ml_string(out/('shared-'+role+'.tsv'))
        setting='Miz3_binding_log.auto_local_proofs := true;;\n' if role=='observed' else ''
        tracked_arg='@DMTCP_TRACKED@' if checkpoint else ml_string(out/'tracked-sources.txt')
        allowed='~tracked:'+tracked_arg+' ' if follow else ''
        if tail:allowed+='~then_needs:'+ml_list(tail)+' '
        if common_parent and directories:allowed+='~uncaptured:'+ml_list(sorted(extra_sources))+' '
        return (setting+'needs "miz3/miz3_shared_context.ml";;\nMiz3_shared_context.prepare '+allowed+
                ml_list(files)+' '+ml_string(shared)+' '+receipt+';;\n')
    fixed_runtime = runtime if workers is None else None
    runtime_bytes = archive_runtime(fixed_runtime, out).encode() if fixed_runtime is not None else None
    if workers is not None:
        producer,reader=workers
    else:
        bootstrap_sites=[(f,offset) for f in core_files for offset in local_sites.get(f,())]
        producer=WarmHOL(root,out,not common_parent,
                         preparation=preparation('ordinary-parent' if common_parent else 'observed'),runtime=fixed_runtime,
                         core_files=core_files,local_sites=bootstrap_sites,prefixes=prefixes,
                         shared_needs=[shared, *tail] if common_parent and shared else (),
                         checkpoint_preparation=preparation('ordinary-parent', checkpoint=True) if common_parent else None)
        if common_parent:
            # WarmHOL.start always forks. The untouched ordinary parent never
            # executes an article, installs the observer, or sees written proofs.
            reader=producer
        else:
            def ordinary_server():
                return WarmHOL(root,out,False,preparation=preparation('reader'),runtime=fixed_runtime,prefixes=prefixes,
                               shared_needs=[shared, *tail] if shared else (),
                               checkpoint_preparation=preparation('reader', checkpoint=True) if shared else None)
            reader=DeferredHOL(ordinary_server) if getattr(args,'defer_reader',False) else ordinary_server()
    state_lock=Lock()
    def process(item):
        name,roots=item
        selected=sorted({i for f in selection_scope[name] for i in selected_by_file.get(f,())})
        sites=sorted((file,n) for file in selection_scope[name] for n in local_sites.get(file,()))
        cache_name=name+'\0local-site-observation-coverage\0'+json.dumps(sites) if sites else name
        if tail:cache_name+='\0additional-shared-needs\0'+json.dumps(tail)
        if common_parent:cache_name+='\0ordinary-shared-parent'
        if follow:cache_name+='\0follow-first-needs'
        if shared:cache_name+='\0shared-first-need\0'+shared
        private=getattr(args,'private_module_proofs',False) and not name.startswith('core/')
        if private:cache_name+='\0typed-private-module-proofs'
        if private_sources:cache_name+='\0private-module-sources\0'+json.dumps(private_sources)
        if selected:cache_name+='\0selected-bindings-with-observation-coverage\0'+json.dumps(selected)
        if entry_only:cache_name+='\0entry-bindings-only'
        if directories:cache_name+='\0binding-directories\0'+json.dumps(directories)
        # These entries bind names used to compile the core checker (for example
        # length in 100/chords.ml). The article can use its mathematical binding
        # after the checker has captured the original OCaml one. The article
        # on transcendence of e also introduces a HOL constant g that would
        # capture a free variable in the checker startup (Examples/holby.ml).
        early_checker = getattr(args, 'checker_before_source', False) or any(
            f in ('Unity/make.ml','Arithmetic/make.ml','Complex/make.ml','100/chords.ml',
                  '100/e_is_transcendental.ml') for f in roots)
        if early_checker:cache_name+='\0checker-before-source' 
        if prefer_original:cache_name+='\0prefer-original-tactic'
        if refresh:cache_name+='\0presentation-renderer\0'+renderer
        if prefixes:cache_name+='\0source-prefix\0'+json.dumps(prefix_receipt,sort_keys=True)
        if window_context:cache_name+='\0source-window-context\0'+json.dumps(context_receipt,sort_keys=True)
        key=hashlib.sha256(cache_name.encode()).hexdigest()[:20]
        archive=archives/(key+'.zip')
        if archive.exists(): return
        with state_lock:
            if not sites and not private and not private_sources and not selected and name.startswith('source/') and all(f in reached for f in roots): return
        directory=out/('work-'+key); directory.mkdir(exist_ok=True)
        bootstrap=name.startswith('core/') and roots[0] in core_files
        meta=dict(profile=name,roots=roots)
        if early_checker:meta['checker_before_source']=True
        if prefer_original:meta['prefer_original_tactic']=True
        if bootstrap:meta['source_mode']='original hol_lib.ml bootstrap' 
        if refresh:meta['presentation_renderer']=renderer
        if selected:meta['selected_target_positions']=selected
        if sites:meta['local_sites']=sites
        private_files=list(dict.fromkeys([*(roots if private else []),*private_sources]))
        if private_files:meta['private_module_sources']=private_files
        if shared:meta['shared_first_need']=shared
        if tail:meta['shared_needs_in_order']=[shared,*tail]
        if common_parent:meta['ordinary_shared_parent']=True
        if follow:meta['follow_first_needs']=True
        if prefixes:
            meta.update(source_commit=pin,ordinary_source_prefixes=prefix_receipt,through_binding=through)
        if window_context:meta['source_window_context']=context_receipt
        scope_files=sorted(set(roots)|extra_sources) if entry_only else []
        if entry_only:
            meta['scope']='selected bindings'
            if len(scope_files)==1 and not prefixes:meta['complete_source_inventory']=scope_files[0]
            else:meta['complete_source_inventories']=[]
            if directories:meta['binding_directories']=directories
        (directory/'profile.json').write_text(json.dumps(meta))
        runtime_file=directory/'toolchain-runtime.tsv'
        reader_file=directory/'reader-toolchain-runtime.tsv'
        if not (directory/'original.ok').exists():
            if runtime_bytes is None:
                runtime_file.unlink(missing_ok=True)
            else:
                runtime_file.write_bytes(runtime_bytes)
        if implementation_profile(name):
            status=implementation_profile(name)
            (directory/'status.txt').write_text(status+'\n')
        elif not roots or any(not (root/f).is_file() for f in roots):
            status='upstream build recipe' if not roots else 'missing upstream load target'
            (directory/'status.txt').write_text(status+'\n')
        else:
            # Boyer_Moore opens Unix at top level. Compile Miz3's standard
            # HOL_BY dependency before Unix.time shadows HOL's timing wrapper.
            preload='needs "Examples/holby.ml";;\n' if any(f in ('Boyer_Moore/make.ml','Examples/mizar.ml') for f in roots) else ''
            native_file=native_source(root,roots)
            native_example=any(f.startswith('miz3/Samples/') for f in roots) or bool(native_file)
            if native_example and roots!=[GEOMETRY_DRIVER]:
                # The original quotations run while their ML file is loading.
                # Apply the same wall-time allowance as the subsequent disk replay.
                preload=f'needs "miz3/make.ml";;\ntimeout := {int(args.seconds)};;\n'
            timing=timing_setup(roots)
            if timing:
                preload+=timing+'miz3_recorded_timing := true;;\n'
                meta['explicit_timeouts']=dict(files={f:TIMED_SAMPLES[f] for f in roots if f in TIMED_SAMPLES},retry_seconds=60,trigger='HOL Timeout')
                (directory/'profile.json').write_text(json.dumps(meta))
            reader_preload=preload
            native_sources = (list(suite_budgets(root)) if roots==NATIVE_SUITE else
                              [native_file] if native_file and roots!=[GEOMETRY_DRIVER] else [])
            native_observer = ''
            if native_sources:
                paths = ml_list(native_sources)
                native_observer = ('Miz3_source_scope.track_native_files '+paths+' horizon default_prover;;\n'
                                   'Miz3_binding_log.observe_native_files '+paths+';;\n'
                                   'let miz3_accept_native = thm;;\n'
                                   'let thm steps = Miz3_binding_log.note_native (miz3_accept_native steps);;\n')
                if roots!=NATIVE_SUITE:
                    preload+=native_observer
            # UNITY binds e to a term. Arithmetic rebinds alpha and the last Complex
            # examples rebind the OCaml list function length to a HOL theorem.
            # Compile the checker while its core tactic and alpha-conversion
            # bindings are still visible. Observe the actual theories afterward.
            if early_checker:
                preload='needs "miz3/miz3_corpus_profile.ml";;\n'+preload
                reader_preload='needs "miz3/make.ml";;\nneeds "miz3/miz3_hol_recheck.ml";;\n'+reader_preload
            load_commands = ['loadt '+ml_string(f)+';;\n' for f in roots]
            if roots == NATIVE_SUITE:
                # The suite loads the checker itself, which creates a fresh
                # one-second timeout. Set the normal batch allowance only
                # after that load, and execute both original test entries.
                load_commands.insert(1, f'timeout := {int(args.seconds)};;\n' + suite_timing_setup(root))
                load_commands.append('Hol_loader.file_loader := miz3_suite_loader;;\n')
                meta['native_inference_seconds'] = int(args.seconds)
                meta['explicit_timeouts'] = dict(files=suite_budgets(root),
                                                 retry_seconds=60, trigger='HOL Timeout')
                (directory/'profile.json').write_text(json.dumps(meta))
            load = ''.join(load_commands)
            get_files="""let miz3_original_files = List.map fst miz3_load_receipts @
        (Miz3_binding_log.bindings () |> List.map (fun (id,_) -> List.nth (String.split_on_char ':' id) 1))
        |> List.filter (fun f -> String.contains f '/') |> List.sort_uniq compare;;\n"""
            if roots==NATIVE_SUITE:
                # The suite executes this checkout's extended Miz3 checker.
                # Its implementation bindings do not belong to the pinned
                # mathematical sources collected by this profile.
                get_files+='let miz3_original_files = List.filter ((<>) "miz3/miz3.ml") miz3_original_files;;\n'
            if preload:
                get_files+='let miz3_original_files = subtract miz3_original_files miz3_preload_files;;\n'
            if native_file and roots==[GEOMETRY_DRIVER]:
                get_files+='let miz3_original_files = List.filter (fun f -> List.mem f '+ml_list([GEOMETRY_DRIVER,native_file])+') miz3_original_files;;\n'
            # Mizarlight installs a Camlp5 grammar reserving words such as
            # "at" and "proof". Compile the native tools before that grammar
            # changes. Retain the theorem environment being loaded below.
            prefix_profile=roots==['Mizarlight/duality.ml']
            dialect='Mizarlight/make.ml' in roots or prefix_profile
            if prefix_profile:
                # The next file declares concrete types Point and Line.
                # In duality.ml these same two names are type variables.
                original=(root/'Mizarlight/make.ml').read_text()
                boundary='loadt "Mizarlight/duality.ml";;'
                if original.count(boundary)!=1:raise ValueError('ambiguous Mizarlight driver boundary')
                prefix=directory/'dialect-prefix.ml'
                prefix.write_text(original[:original.index(boundary)+len(boundary)]+'\n')
                load='loadt '+ml_string(prefix)+';;\n'
                meta.update(inline_roots=['Mizarlight/make.ml'],replay_driver=prefix.name)
                (directory/'profile.json').write_text(json.dumps(meta))
            early='needs "miz3/miz3_corpus_profile.ml";;\n' if dialect else ''
            if dialect:
                get_files+='let miz3_original_files = List.filter (String.starts_with ~prefix:"Mizarlight/") miz3_original_files;;\n'
                get_files+='Miz3_hol_input.reader_syntax := Miz3_parse_scope.snapshot ();;\n'
            if bootstrap:
                # The producer observed these original phrases as HOL loaded.
                # A second load here could redefine constants or capture later grammar.
                load=''
                file=ml_string(roots[0])
                get_files=f'let miz3_original_files = [{file}];;\n'
            loaded=directory/'original-loaded.ok' 
            # The suite creates thm, horizon and default_prover in its first
            # command. Observe the actual theorem object at both subsequent
            # visits. The ordinary reader executes the original loader commands.
            observed_load = (load_commands[0]+native_observer+''.join(load_commands[1:])
                             if roots==NATIVE_SUITE else load)
            traced=trace_source_loads(observed_load,producer.root if prefixes else root,
                                      out/'tracked-sources.txt',directory/'load-trace.tsv')
            if bootstrap:
                expected=hashlib.md5((root/roots[0]).read_bytes()).hexdigest()
                traced=(f'let miz3_core_digest = Hashtbl.find Miz3_binding_log.bootstrap_loads {file};;\n'
                        f'if miz3_core_digest <> {ml_string(expected)} then failwith "Different HOL bootstrap source";;\n'
                        'let () = let oc = open_out '+ml_string(directory/'load-trace.tsv')+' in '
                        f'Fun.protect ~finally:(fun () -> close_out oc) (fun () -> Printf.fprintf oc "%s\\t%s\\n" {file} miz3_core_digest);;\n')
            preloaded=(preload+"let miz3_preload_files = Miz3_binding_log.bindings () |> List.map (fun (id,_) -> List.nth (String.split_on_char ':' id) 1) |> List.sort_uniq compare;;\n") if preload else ''
            early+='Miz3_binding_log.auto_local_proofs := true;;\n'
            if private_files:
                early+='needs "miz3/miz3_private_modules.ml";;\n'
                early+=f'Miz3_private_modules.observe !hol_dir {ml_list(private_files)};;\n'
            if sites:
                local_values=';'.join(f'({ml_string(file)},{n})' for file,n in sites)
                early+=f'Miz3_binding_log.local_sites := [{local_values}];;\n'
            proof_files = ml_list(scope_files) if entry_only else 'miz3_original_files'
            source=('needs "miz3/miz3_source_inventory.ml";;\n'+early+preloaded+traced+
                    'close_out (open_out '+ml_string(loaded)+');;\n'+get_files+
                    'let miz3_original_bindings = Miz3_binding_log.bindings ();;\n'+
                    'let miz3_original_inventory = Miz3_source_inventory.collect miz3_original_bindings '+proof_files+';;\n'+
                    'Miz3_source_inventory.write '+ml_string(directory)+' miz3_original_inventory;;\n'+
                    'let () = let oc = open_out_bin '+ml_string(directory/'loaded.tsv')+' in '+
                    'Fun.protect ~finally:(fun () -> close_out oc) (fun () -> output_string oc (String.concat "\\n" miz3_original_files));;\n'+
                    'needs "miz3/miz3_corpus_profile.ml";;\n')
            if common_parent:
                source=('needs "miz3/miz3_binding_log.ml";;\n'
                        'needs "miz3/miz3_source_scope.ml";;\n'
                        'needs "miz3/miz3_parse_scope.ml";;\n'
                        'Miz3_binding_log.install !hol_dir;;\n'
                        'Miz3_source_scope.install ();;\n'
                        'Miz3_source_scope.track_syntax (fun () -> let syntax=Miz3_parse_scope.snapshot () in fun () -> Miz3_parse_scope.enter syntax);;\n'
                        +source_simplifier_setup(fixed_runtime)+source)
            if native_sources:
                source+=('Miz3_hol_batch.at_native := Miz3_source_scope.at_native;;\n'
                         'Miz3_hol_batch.original_native := Miz3_binding_log.was_native;;\n')
            if prefer_original:
                source+='Miz3_hol_input.prefer_original_tactic := true;;\n'
            inventory_arg='miz3_original_inventory'
            if selected:
                targets=ml_list(selected)
                source+=(f'let miz3_selected_inventory = Stdlib.List.filter '
                         f'(fun (id, _) -> Stdlib.List.mem id {targets}) miz3_original_inventory;;\n')
                inventory_arg='miz3_selected_inventory'
            source+=f'miz3_profile ~captured:miz3_original_bindings ~inventory:{inventory_arg} ~priority_files:{ml_list(roots)} {ml_string(directory)} {proof_files} {ml_string(knownfile)} {args.jobs} {args.seconds}.;;'
            if native_file or roots==NATIVE_SUITE:
                native_files=ml_list([native_file]) if native_file else '(List.filter (String.starts_with ~prefix:"miz3/Samples/") miz3_original_files)'
                source+='\nneeds "miz3/miz3_source_spans.ml";;\nMiz3_source_spans.write !hol_dir '+native_files+' '+ml_string(directory/'native-spans.tsv')+';;'
            def ordinary_fork(role):
                if not common_parent:return ''
                receipt=ml_string(directory/(role+'-fork.tsv'))
                return ('let () = (try ignore(Env.lookup_module ~use:false ~loc:Location.none '
                        '(Longident.Lident "Miz3_binding_log") !Toploop.toplevel_env); '
                        'failwith "Observed HOL state in ordinary fork" with Env.Error _ -> ()); '
                        'let ch=open_out '+receipt+' in Fun.protect ~finally:(fun () -> close_out ch) '
                        '(fun () -> Printf.fprintf ch "%d\\t%d\\n" (Unix.getppid ()) (Unix.getpid ()));;\n')
            source=ordinary_fork('producer')+source
            print('Importing',name,flush=True)
            produced=directory/'original.ok'
            if not produced.is_file(): loaded.unlink(missing_ok=True)
            interrupted = not produced.is_file() and not producer.wait(
                producer.start(directory,source,'original'),loading=loaded,load_seconds=args.load_seconds)
            if interrupted and not recover_partial_producer(directory):
                status=('source load timeout' if (directory/'original.timeout').exists() else
                        'import interrupted after source load' if loaded.is_file() else 'source load or importer failed')
            else:
                if not has_proofs_to_check(directory):
                    status='checked'
                else:
                    cold_loaded=directory/'independent-loaded.ok'
                    check=reader_preload+load+'close_out (open_out '+ml_string(cold_loaded)+');;\nneeds "miz3/make.ml";;\nneeds "miz3/miz3_hol_recheck.ml";;\n'
                    if dialect:check='needs "miz3/make.ml";;\nneeds "miz3/miz3_hol_recheck.ml";;\n'+check
                    check+=f'Miz3_hol_recheck.replay ~jobs:{args.jobs} ~seconds:{args.seconds} {ml_string(directory/"proofs")} {ml_string(directory/"disk.tsv")};;'
                    positioned=native_reader(producer.root if prefixes else root,directory,roots,args.seconds,cold_loaded,jobs=args.jobs)
                    if positioned is not None:check=positioned
                    if prefixes:
                        expected=';'.join(f'({ml_string(file)},{ml_string(hashlib.md5(data).hexdigest())})'
                                          for file,data in prefixes.items())
                        check=('List.iter (fun (file,md) -> if Digest.to_hex(Digest.file(Filename.concat !hol_dir file)) '
                               '<> md then failwith ("Different reader source prefix: "^file)) '
                               f'[{expected}];;\n'+check)
                    start_reader_receipts(directory)
                    # Preserve the actual reader runtime each time it starts.
                    # It can differ from an earlier producer on resume.
                    if runtime_bytes is None:
                        reader_file.unlink(missing_ok=True)
                    else:
                        reader_file.write_bytes(runtime_bytes)
                    (directory/'independent.ok').unlink(missing_ok=True)
                    finished=reader.wait(reader.start(directory,ordinary_fork('reader')+check,'independent'),loading=cold_loaded,load_seconds=args.load_seconds)
                    if finished:status='checked'
                    elif positioned is None and recover_reader(directory):status='partial'
                    elif cold_loaded.is_file():status='independent read interrupted after source load'
                    else:status='independent load failed'
                if status=='checked':
                    produced=(directory/'proofs/results.tsv').read_text().splitlines()
                    disk=(directory/'disk.tsv').read_text().splitlines()
                    expected={r.split('\t',1)[0] for r in (directory/'proofs/checked.tsv').read_text().splitlines()}
                    witnessed={r.split('\t',1)[0] for r in disk if r.endswith('\tchecked')}
                    if interrupted or len(disk)!=len(expected) or witnessed!=expected or any(r.split('\t')[1] not in ('declaration','checked') for r in produced):
                        status='partial'
            inventory_path=directory/'inventory.tsv'
            if (selected or sites) and loaded.is_file() and inventory_path.is_file():
                observed={line.split('\t',1)[0] for line in inventory_path.read_text().splitlines()}
                missing=sorted(set(selected)-observed)
                local_observed=set()
                if sites:
                    for ident in observed:
                        _,file,_,_,binding,_=ident.split(':')
                        local_name=binding.rsplit('.',1)[-1]
                        offset=local_name.removeprefix('__miz3_local_')
                        if offset != local_name and offset.isdecimal():
                            local_observed.add((file,int(offset)))
                missing_sites=sorted(set(sites)-local_observed)
                if missing:
                    meta['unobserved_selected_positions']=missing
                if missing_sites:
                    meta['unobserved_local_sites']=missing_sites
                if missing or missing_sites:
                    if status=='checked':status='partial'
                    (directory/'profile.json').write_text(json.dumps(meta))
            (directory/'status.txt').write_text(status+'\n')
        if 'complete_source_inventories' in meta and (directory/'inventory.tsv').is_file() and (directory/'loaded.tsv').is_file():
            observed=(directory/'loaded.tsv').read_text().splitlines()
            if prefixes:
                trace=dict(line.split('\t',1) for line in (directory/'load-trace.tsv').read_text().splitlines())
                if any(trace.get(file)!=hashlib.md5(data).hexdigest() for file,data in prefixes.items()):
                    raise ValueError('Original source prefix did not return with its recorded digest')
                observed=[file for file in observed if file not in prefixes]
                (directory/'loaded.tsv').write_text(''.join(file+'\n' for file in observed))
            meta['complete_source_inventories']=sorted(set(scope_files).intersection(observed))
            (directory/'profile.json').write_text(json.dumps(meta))
        if common_parent:
            forks={role:[int(n) for n in path.read_text().split()] for role in ('producer','reader')
                   if (path:=directory/(role+'-fork.tsv')).is_file()}
            if 'reader' in forks and ('producer' not in forks or forks['reader'][1]==forks['producer'][1]):
                raise ValueError('Missing independent producer and reader fork receipts')
            meta['ordinary_forks_parent_and_child_pid']=forks
            (directory/'profile.json').write_text(json.dumps(meta))
        if shared:
            prefix_evidence=[]
            context_files=[window_context] if window_context else roots
            for role in (('ordinary-parent',) if common_parent else ('observed','reader')):
                receipt=out/('shared-'+role+'.tsv')
                if receipt.is_file():
                    prefix_evidence.extend(role+'\t'+line for line in receipt.read_text().splitlines()
                                           if line.split('\t',1)[0] in context_files)
            (directory/'shared-first-need.tsv').write_text(''.join(line+'\n' for line in prefix_evidence))
        archive_profile(directory,archive)
        with ZipFile(archive) as z:
            with state_lock:
                before=len(known)
                learn(z,known,reached)
                if len(known)!=before:publish_known()
            statuses=Counter(r.split('\t')[1] for r in read_rows(z,'proofs/results.tsv')) if 'proofs/results.tsv' in z.namelist() else {}
        with state_lock, (out/'progress.jsonl').open('a') as f:
            f.write(json.dumps(dict(**meta,status=status,results=statuses,archive=archive.name))+'\n')
        print(name,status,statuses,flush=True)
        shutil.rmtree(directory)
    try:
        # Keep a slow upstream loader in its own fork while other files run.
        pending=list(profiles)
        entry_files={name:set(roots) for name,roots in profiles.items()}
        def related(a,b):
            return bool(entry_files[a] and entry_files[b] and
                        (entry_files[a]<=closures[b] or entry_files[b]<=closures[a]))
        with ThreadPoolExecutor(max_workers=args.profiles_at_once) as pool:
            running={}
            while True:
                # A worker can request a version change at a profile boundary.
                # Complete all current checks and seal their receipts first.
                if (out/'drain').is_file(): break
                while pending and len(running)<args.profiles_at_once:
                    # Prefer an unrelated root while its prerequisite is being
                    # checked. If only related work remains, keep all slots busy.
                    idx=next((k for k,name in enumerate(pending) if
                              all(not related(name,active) for active in running.values())),0)
                    name=pending.pop(idx)
                    running[pool.submit(process,(name,profiles[name]))]=name
                if not running: break
                finished,_=wait(running,return_when=FIRST_COMPLETED)
                for job in finished:
                    name = running.pop(job)
                    job.result()
                    if after_profile is not None:
                        after_profile(name, producer, fixed_runtime)
        if after_profiles is not None:
            after_profiles(producer, fixed_runtime)
    finally:
        if workers is None:
            producer.close()
            if reader is not producer:reader.close()


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--root',type=Path,default=Path(__file__).resolve().parents[1])
    p.add_argument('--out',type=Path,required=True)
    p.add_argument('--checkpoint-reader',type=Path,metavar='WORK_DIR',
                   help='seal existing per-proof independent receipts from an active profile in --out/archives')
    p.add_argument('--seed',type=Path,action='append',default=[])
    p.add_argument('--profile',action='append',default=[])
    p.add_argument('--binding',action='append',default=[],metavar='SELECTOR',help='export this original binding and its proof prerequisites in an entry-only profile')
    boundary=p.add_mutually_exclusive_group()
    boundary.add_argument('--through-binding',metavar='SELECTOR',help='stop after this complete binding in one entry-only profile')
    boundary.add_argument('--source-window',nargs=2,type=int,metavar=('START','STOP'),
                          help='load a fresh-session byte range at its original source positions')
    p.add_argument('--source-window-context',metavar='FILE',
                   help='take the shared initial needs for a source window from its original standalone source')
    p.add_argument('--spans',type=Path,help='pinned parser offsets for --through-binding')
    p.add_argument('--prefix-via',action='append',default=[],metavar='FILE',
                   help='original intermediate driver on the route to --through-binding')
    p.add_argument('--core-file',action='append',default=[],metavar='FILE',
                   help='import bindings at their original hol_lib.ml bootstrap positions')
    p.add_argument('--local-site',action='append',default=[],metavar='FILE:BYTE',
                   help='also capture a local proof at its original byte offset in an entry or included source')
    p.add_argument('--private-module-proofs',action='store_true',
                   help='also observe typed theorem bindings hidden by an entry module signature')
    p.add_argument('--private-module-source',action='append',default=[],metavar='FILE',
                   help='also observe typed theorems inside modules in this included source')
    p.add_argument('--refresh-presentations',action='store_true',
                   help='re-export earlier tactic traces and outdated presentations; reuse native proofs and current checked presentations')
    p.add_argument('--prefer-original-tactic',action='store_true',
                   help='try the original compound tactic before rendering its intermediate steps')
    p.add_argument('--profiles-at-once',type=int,default=2)
    p.add_argument('--load-seconds',type=int,default=1800,help='wall-clock budget for each ordinary source load')
    p.add_argument('--defer-reader',action='store_true',help='start the ordinary HOL server when the first written proof needs checking')
    p.add_argument('--checker-before-source',action='store_true',
                   help='initialize Miz3 in both HOL sessions before the original development loads')
    p.add_argument('--runtime-dir',type=Path,
                   help='use archived Miz3 ML files instead of the checkout runtime')
    p.add_argument('--entry-bindings-only',action='store_true',
                   help='export the entry and its proof dependencies while recording the full original load')
    p.add_argument('--include-binding-directory',action='append',default=[],metavar='DIR',
                   help='also export observed bindings in this tracked directory during entry-only runs')
    p.add_argument('--ordinary-shared-parent',action='store_true',
                   help='fork the producer and checker from the same ordinary core or shared prerequisite')
    p.add_argument('--additional-shared-need',action='append',default=[],metavar='FILE',
                   help='extend the shared prefix by one immediately consecutive literal needs command')
    p.add_argument('--shared-first-need',help='fork after the identical first needs command in the first source of each profile')
    p.add_argument('--plan-only',action='store_true')
    p.add_argument('--follow-first-needs',action='store_true',
                   help='also follow consecutive initial literal needs calls in pinned prerequisites when sharing a load')
    p.add_argument('--jobs',type=int,default=2)
    p.add_argument('--seconds',type=int,default=180)
    args=p.parse_args()
    if min(args.jobs,args.profiles_at_once,args.load_seconds,args.seconds)<1:p.error('time and worker limits must be positive')
    if bool(args.through_binding)!=bool(args.spans) or (args.prefix_via and not args.through_binding):
        p.error('--through-binding and --spans are required together, with optional --prefix-via')
    if args.checkpoint_reader is not None:
        count=checkpoint_reader(args.checkpoint_reader,args.out)
        print(f'{count} independently checked proofs in the reader checkpoint')
    else:
        run(args)

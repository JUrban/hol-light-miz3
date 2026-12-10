#!/usr/bin/env python3
"""Run native Miz3 on upstream test loads and supplemental HOL source files."""
import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from threading import Lock
from collections import Counter
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
from zipfile import ZipFile, ZIP_DEFLATED

from hol_miz3_worker import WarmHOL
from run_hol_miz3 import ml_string


def ml_list(items):
    return '['+';'.join(map(ml_string,items))+']'

def trace_source_loads(load, root, tracked, receipt):
    """Observe successful HOL loader calls, including drivers with no theorem-valued bindings."""
    return ('''let miz3_tracked_sources =
      let ch = open_in TRACKED in
      Fun.protect ~finally:(fun () -> close_in ch) (fun () ->
        let files = Hashtbl.create 1024 in
        (try while true do Hashtbl.add files (input_line ch) () done with End_of_file -> ()); files);;
let miz3_loaded_sources = ref [];;
let miz3_previous_loader = !Hol_loader.file_loader;;
Hol_loader.file_loader := (fun file ->
    let ok = miz3_previous_loader file in
    if ok then (try
      let path = Unix.realpath file in
      if String.starts_with ~prefix:ROOT path then begin
        let offset = String.length ROOT in let name = String.sub path offset (String.length path - offset) in
        if Hashtbl.mem miz3_tracked_sources name then
          miz3_loaded_sources := (name,Digest.to_hex (Digest.file path)) :: !miz3_loaded_sources
      end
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
    # This optional example is commented out in the upstream Rqe driver.
    # Its first expression calls the elimination procedure defined at the
    # end of that driver. Evaluate the original example after loading it.
    if 'source/Rqe/examples.ml' in plan:
        plan['source/Rqe/examples.ml']=['Rqe/make.ml','Rqe/examples.ml']
    files_by_profile={name:dependencies(roots) for name,roots in plan.items()}
    if closures is not None:closures.update(files_by_profile)
    sizes={f:(root/f).stat().st_size for f in sources}
    return dict(sorted(plan.items(),key=lambda x:(x[0].startswith('source/'),sum(sizes[f] for f in files_by_profile[x[0]]),x[0]))),tracked


def archive_profile(directory, archive):
    with ZipFile(archive.with_suffix('.partial'),'w',ZIP_DEFLATED,compresslevel=5) as z:
        for f in directory.rglob('*'):
            if not f.is_file() or f.name in ('known.tsv','original.ml','independent.ml') or f.name.endswith(('.ok','.pid','.tmp')): continue
            if 'disk.tsv.parts' in f.parts or (f.parent.name=='proofs' and re.fullmatch('[a-f0-9]{32}\\.tsv',f.name)): continue
            z.write(f,f.relative_to(directory))
    with ZipFile(archive.with_suffix('.partial')) as z:
        if z.testzip() is not None: raise ValueError(f'Corrupt archive for {directory}')
    archive.with_suffix('.partial').replace(archive)


def read_rows(z,name):
    return z.read(name).decode().splitlines()


def inventoried_sources(meta, loaded):
    """Files for which this attempt enumerated all observed theorem bindings."""
    if meta.get('scope')=='selected bindings' or meta.get('resumed_proof_from'):
        full=meta.get('complete_source_inventory')
        return {full} if full in loaded else set()
    return set(loaded)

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


def run(args, *, workers=None):
    root=args.root.resolve(); out=args.out.resolve(); out.mkdir(parents=True,exist_ok=True)
    closures={}
    profiles,tracked=upstream_plan(root,closures=closures)
    if args.plan_only:
        print(json.dumps(profiles,indent=2)); return
    if args.profile: profiles={n:profiles[n] for n in args.profile}
    local_sites={}
    root_files={f for paths in profiles.values() for f in paths}
    for spec in getattr(args,'local_site',[]):
        file,colon,offset=spec.rpartition(':')
        if not colon or not offset.isdecimal() or file not in root_files:
            raise ValueError(f'Local site must name an entry file and original byte offset: {spec}')
        local_sites.setdefault(file,set()).add(int(offset))
    (out/'plan.json').write_text(json.dumps(profiles,indent=2)+'\n')
    (out/'tracked-sources.txt').write_text(''.join(f+'\n' for f in tracked))
    archives=out/'archives'; archives.mkdir(exist_ok=True)
    known=set(); reached=set()
    for seed in args.seed:
        with ZipFile(seed) as z:
            members=set(z.namelist())
            for item in sorted(members):
                if not item.endswith('proofs/checked.tsv'): continue
                prefix=item.removesuffix('proofs/checked.tsv')
                if prefix+'disk.tsv' not in members: continue
                disk=dict(r.split('\t',1) for r in read_rows(z,prefix+'disk.tsv'))
                for row in read_rows(z,item):
                    i=row.split('\t',1)[0]; key=hashlib.md5(i.encode()).hexdigest()
                    if disk.get(i)=='checked':
                        seq=z.read(prefix+'proofs/'+key+'.sequent')
                        known.add(i+'\t'+hashlib.md5(seq).hexdigest())
                if prefix+'inventory.tsv' in members and prefix+'proofs/results.tsv' in members:
                    declarations={row.split('\t',1)[0] for row in read_rows(z,prefix+'proofs/results.tsv')
                                  if row.split('\t')[1]=='declaration'}
                    known.update(row for row in read_rows(z,prefix+'inventory.tsv')
                                 if row.split('\t',1)[0] in declarations)
    for archive in sorted(archives.glob('*.zip')):
        with ZipFile(archive) as z: learn(z,known,reached)
    # Each HOL child reads this file after its original sources finish loading.
    # A newly sealed independent result can be reused by an in-flight load.
    knownfile=out/'known-bindings.tsv'
    def publish_known():
        temporary=knownfile.with_suffix('.tmp')
        temporary.write_text(''.join(row+'\n' for row in known))
        temporary.replace(knownfile)
    publish_known()
    producer,reader=workers or (WarmHOL(root,out,True),WarmHOL(root,out,False))
    state_lock=Lock()
    def process(item):
        name,roots=item
        sites=sorted((file,n) for file in roots for n in local_sites.get(file,()))
        cache_name=name+'\0'+json.dumps(sites) if sites else name
        key=hashlib.sha256(cache_name.encode()).hexdigest()[:20]
        archive=archives/(key+'.zip')
        if archive.exists(): return
        with state_lock:
            if not sites and name.startswith('source/') and all(f in reached for f in roots): return
        directory=out/('work-'+key); directory.mkdir(exist_ok=True)
        meta=dict(profile=name,roots=roots)
        if sites:meta['local_sites']=sites
        (directory/'profile.json').write_text(json.dumps(meta))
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
            native_example=any(f.startswith('miz3/Samples/') or f=='RichterHilbertAxiomGeometry/miz3/HilbertAxiom.ml' for f in roots)
            if native_example:
                # The original quotations run while their ML file is loading.
                # Apply the same wall-time allowance as the subsequent disk replay.
                preload=f'needs "miz3/make.ml";;\ntimeout := {int(args.seconds)};;\n'
            load=''.join('loadt '+ml_string(f)+';;\n' for f in roots)
            get_files="""let miz3_original_files = List.map fst miz3_load_receipts @
        (Miz3_binding_log.bindings () |> List.map (fun (id,_) -> List.nth (String.split_on_char ':' id) 1))
        |> List.filter (fun f -> String.contains f '/') |> List.sort_uniq compare;;\n"""
            if preload:
                get_files+='let miz3_original_files = subtract miz3_original_files miz3_preload_files;;\n'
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
            capture=''
            if dialect:
                get_files+='let miz3_original_files = List.filter (String.starts_with ~prefix:"Mizarlight/") miz3_original_files;;\n'
                get_files+='Miz3_hol_input.reader_syntax := Miz3_parse_scope.snapshot ();;\n'
                capture=' ~captured:(Miz3_binding_log.bindings ())'
            loaded=directory/'original-loaded.ok' 
            traced=trace_source_loads(load,root,out/'tracked-sources.txt',directory/'load-trace.tsv')
            preloaded=(preload+"let miz3_preload_files = Miz3_binding_log.bindings () |> List.map (fun (id,_) -> List.nth (String.split_on_char ':' id) 1) |> List.sort_uniq compare;;\n") if preload else ''
            early+='Miz3_binding_log.auto_local_proofs := true;;\n'
            if sites:
                local_values=';'.join(f'({ml_string(file)},{n})' for file,n in sites)
                early+=f'Miz3_binding_log.local_sites := [{local_values}];;\n'
                traced+='Miz3_binding_log.require_local_sites ();;\n'
            source=early+preloaded+traced+'close_out (open_out '+ml_string(loaded)+');;\n'+get_files+'needs "miz3/miz3_corpus_profile.ml";;\n'
            source+='Miz3_hol_jobs.write '+ml_string(directory/'loaded.tsv')+' (String.concat "\\n" miz3_original_files);;\n'
            source+=f'miz3_profile{capture} {ml_string(directory)} miz3_original_files {ml_string(knownfile)} {args.jobs} {args.seconds}.;;'
            print('Importing',name,flush=True)
            produced=directory/'original.ok'
            if not produced.is_file(): loaded.unlink(missing_ok=True)
            if not produced.is_file() and not producer.wait(producer.start(directory,source,'original'),loading=loaded,load_seconds=args.load_seconds):
                status='source load timeout' if (directory/'original.timeout').exists() else 'source load or importer failed'
            else:
                cold_loaded=directory/'independent-loaded.ok'; cold_loaded.unlink(missing_ok=True)
                check=preload+load+'close_out (open_out '+ml_string(cold_loaded)+');;\nneeds "miz3/make.ml";;\nneeds "miz3/miz3_hol_recheck.ml";;\n'
                if dialect:check='needs "miz3/make.ml";;\nneeds "miz3/miz3_hol_recheck.ml";;\n'+check
                check+=f'Miz3_hol_recheck.replay ~jobs:{args.jobs} ~seconds:{args.seconds} {ml_string(directory/"proofs")} {ml_string(directory/"disk.tsv")};;'
                status='checked' if reader.wait(reader.start(directory,check,'independent'),loading=cold_loaded,load_seconds=args.load_seconds) else 'independent load failed'
                if status=='checked':
                    produced=(directory/'proofs/results.tsv').read_text().splitlines()
                    disk=(directory/'disk.tsv').read_text().splitlines()
                    if any(r.split('\t')[1] not in ('declaration','checked') for r in produced) or any(r.split('\t',1)[1]!='checked' for r in disk):
                        status='partial'
            (directory/'status.txt').write_text(status+'\n')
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
                    del running[job]
                    job.result()
    finally:
        if workers is None:
            producer.close(); reader.close()


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--root',type=Path,default=Path(__file__).resolve().parents[1])
    p.add_argument('--out',type=Path,required=True)
    p.add_argument('--seed',type=Path,action='append',default=[])
    p.add_argument('--profile',action='append',default=[])
    p.add_argument('--local-site',action='append',default=[],metavar='FILE:BYTE',
                   help='also capture a named local proof at its original byte offset in an entry file')
    p.add_argument('--profiles-at-once',type=int,default=2)
    p.add_argument('--load-seconds',type=int,default=1800,help='wall-clock budget for each ordinary source load')
    p.add_argument('--plan-only',action='store_true')
    p.add_argument('--jobs',type=int,default=2)
    p.add_argument('--seconds',type=int,default=180)
    args=p.parse_args()
    if min(args.jobs,args.profiles_at_once,args.load_seconds,args.seconds)<1:p.error('time and worker limits must be positive')
    run(args)

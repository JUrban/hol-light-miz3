"""Seal consecutive proof batches while reusing one original source load in each HOL fork."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import fcntl
import gzip
from hashlib import md5, sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time
from zipfile import ZipFile

parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('--root',required=True,type=Path)
parser.add_argument('--out',required=True,type=Path)
parser.add_argument('--profile',required=True)
parser.add_argument('--initial-need',required=True,action='append')
parser.add_argument('--batch-size',type=int,default=64)
parser.add_argument('--jobs',type=int,default=1)
parser.add_argument('--seconds',type=int,default=180)
parser.add_argument('--load-seconds',type=int,default=21600)
parser.add_argument('--runtime-dir',type=Path,
                    help='frozen Miz3 ML directory used by a preceding run')
parser.add_argument('--through-binding',help='stop after this complete original top-level binding')
parser.add_argument('--spans',type=Path,help='pinned parser offsets for --through-binding')
parser.add_argument('--compatibility-repairs',type=Path,
                    help='load a recorded, byte-position-preserving repair of the entry in both HOL forks')
parser.add_argument('--reuse-checked-from',type=Path,action='append',default=[],
                    help='directory of earlier checked archives whose original sequents can be matched')
parser.add_argument('--binding',action='append',default=[],help='export only the selected original binding')
parser.add_argument('--local-site',action='append',default=[],metavar='FILE:BYTE',
                    help='also capture a lemma at its original byte offset in the entry')
args=parser.parse_args()
if min(args.batch_size,args.jobs,args.seconds,args.load_seconds)<1:parser.error('Positive limits required')
if bool(args.through_binding)!=bool(args.spans):parser.error('--through-binding and --spans are required together')
root=args.root.resolve()
out=args.out.resolve()
out.mkdir(parents=True,exist_ok=True)
lock=(out/'import.lock').open('a')
fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
use_dmtcp=bool(os.getenv('MIZ3_DMTCP_CACHE'))
if not use_dmtcp:
    sys.path.insert(0,str(root/'miz3'))
from run_hol_miz3 import ml_string as ml,phrase_prefixes,runtime_snapshot,source_simplifier_setup
from hol_miz3_worker import WarmHOL
from run_hol_miz3_corpus import archive_profile,ml_list,source_batches,trace_source_loads,upstream_plan

profiles,tracked=upstream_plan(root)
entry,=profiles[args.profile]
local_sites=[]
for spec in args.local_site:
    file,colon,offset=spec.rpartition(':')
    if file!=entry or not colon or not offset.isdecimal():
        parser.error('--local-site must name the entry file and original byte offset')
    local_sites.append((file,int(offset)))
local_sites=sorted(set(local_sites))
assert all(p in tracked for p in [entry,*args.initial_need])
pin=subprocess.check_output(['git','-C',root,'rev-parse','HEAD'],text=True).strip()
def stock(path):
    data=(root/path).read_bytes()
    if data!=subprocess.check_output(['git','-C',root,'show',pin+':'+path]):raise ValueError(path)
    return data
for source in [entry,*args.initial_need]:stock(source)
prefixes={}
prefix_receipt=None
compatibility=None
if args.through_binding:
    if args.through_binding.split(':')[1:2]!=[entry]:
        parser.error('--through-binding must identify a binding in the entry file')
    prefixes=phrase_prefixes(root,entry,args.through_binding,args.spans)
    prefix_receipt=dict(file=entry,through_binding=args.through_binding,bytes=len(prefixes[entry]),
                        prefix_sha256=sha256(prefixes[entry]).hexdigest(),source_sha256=sha256(stock(entry)).hexdigest())
if args.compatibility_repairs:
    compatibility=json.loads(args.compatibility_repairs.read_text())
    original=stock(entry)
    if (compatibility['source_commit']!=pin or compatibility['file']!=entry or
            compatibility['original_sha256']!=sha256(original).hexdigest()):
        raise ValueError('Compatibility repair does not refer to the original entry source')
    cursor=0
    contents=bytearray(original)
    for edit in compatibility['edits']:
        start,stop=edit['range']
        before,after=edit['original'].encode(),edit['replacement'].encode()
        if not (cursor<=start<stop<=len(original) and original[start:stop]==before and
                len(after)==len(before) and after.count(b'\n')==before.count(b'\n')):
            raise ValueError(f'Compatibility repair changes source correspondence at byte {start}')
        contents[start:stop]=after
        cursor=stop
    if sha256(contents).hexdigest()!=compatibility['repaired_sha256']:
        raise ValueError('Compatibility repair digest mismatch')
    if prefix_receipt:
        stop=prefix_receipt['bytes']
        if cursor>stop:
            parser.error('Compatibility repairs must lie within the requested source prefix')
        prefixes[entry]=bytes(contents[:stop])
        prefix_receipt['repaired_prefix_sha256']=sha256(prefixes[entry]).hexdigest()
    else:
        prefixes[entry]=bytes(contents)
runtime=runtime_snapshot(root)
if args.runtime_dir is not None:
    frozen={f.name:f.read_bytes() for f in args.runtime_dir.glob('*.ml')}
    if frozen.keys()!=runtime.keys():
        parser.error('the frozen runtime must supply the full set of Miz3 modules')
    runtime=frozen
table=''.join(name+'\t'+sha256(data).hexdigest()+'\n' for name,data in sorted(runtime.items()))
archives=out/'archives'
archives.mkdir(exist_ok=True)
def write(path,data):
    temp=path.with_name(path.name+'.next')
    temp.write_bytes(data)
    temp.replace(path)
def mark(path):return 'close_out(open_out '+ml(path)+');;\n'
def clean_fork(role,d):
    return ('let ()=(try ignore(Env.lookup_module ~use:false ~loc:Location.none (Longident.Lident "Miz3_binding_log") '
            '!Toploop.toplevel_env); failwith "observer in shared ordinary state" with Env.Error _ -> ()); '
            'let oc=open_out '+ml(d/'fork.tsv')+' in Printf.fprintf oc "%d\\t%d\\n" (Unix.getppid()) (Unix.getpid()); close_out oc;;\n')
def serve(d):
    return mark(d/'ready')+'''let ()=
 let rec loop n =
  let base=Filename.concat DIR (string_of_int n) in
  if Sys.file_exists STOP then () else
  if Sys.file_exists(base ^ ".ml") then begin
    loadt (base ^ ".ml"); close_out(open_out(base ^ ".done")); loop(n+1)
  end else begin ignore(Unix.select [] [] [] 0.1); loop n end in
 loop 0;;
'''.replace('DIR',ml(d)).replace('STOP',ml(d/'stop'))
def wait(path,future):
    while not path.is_file():
        if future.done():
            raise RuntimeError(f'HOL stopped before {path.name}, job returned {future.result()}')
        time.sleep(.15)
def request(d,seq,code,job):
    base=d/str(seq)
    write(base.with_suffix('.ml'),code.encode())
    wait(base.with_suffix('.done'),job)
def compress(src,dst):
    with src.open('rb') as inp,gzip.open(dst,'wb',compresslevel=3) as z:shutil.copyfileobj(inp,z)
with tempfile.TemporaryDirectory(prefix='library-batches-') as name:
    work=Path(name)
    original=work/'producer'
    reader=work/'ordinary'
    original.mkdir();reader.mkdir()
    tracked_file=work/'tracked.txt'
    tracked_file.write_text('\n'.join(sorted(tracked))+'\n')
    shared=work/'shared.tsv'
    spans_root='!hol_dir'
    if compatibility is not None:
        # A repair can shorten the parsed tactic while preserving all source
        # offsets. Record replacement ranges from the original expression.
        originals=work/'source-spans-original'
        source=originals/entry
        source.parent.mkdir(parents=True,exist_ok=True)
        size=prefix_receipt['bytes'] if prefix_receipt else None
        source.write_bytes(stock(entry)[:size])
        spans_root=ml(originals)
    prepare=('needs "miz3/miz3_shared_context.ml";;\nMiz3_shared_context.prepare ~then_needs:'+ml_list(args.initial_need[1:])+
             ' ~uncaptured:'+ml_list([entry])+' '+ml_list([entry])+' '+ml(args.initial_need[0])+' @DMTCP_RECEIPT@;;\n')
    checkpoint={'shared_needs':args.initial_need,'checkpoint_preparation':prepare} if use_dmtcp else {}
    server=WarmHOL(root,work,False,preparation=prepare.replace('@DMTCP_RECEIPT@',ml(shared)),
                   runtime=runtime,prefixes=prefixes,**checkpoint)
    pool=ThreadPoolExecutor(2)
    tasks={}
    try:
        # Resolve source paths using the very checkout with which this new ordinary core was bootstrapped.
        def original_load(d):
            return trace_source_loads('loadt '+ml(entry)+';;\n',server.root,tracked_file,d/'trace.tsv')+mark(d/'loaded')
        locals_setup=''
        if local_sites:
            sites=';'.join(f'({ml(file)},{offset})' for file,offset in local_sites)
            locals_setup=f'Miz3_binding_log.local_sites := [{sites}];;\n'
        producer_code=(clean_fork('producer',original)+'needs "miz3/miz3_binding_log.ml";;\n'
              'needs "miz3/miz3_source_scope.ml";;\nneeds "miz3/miz3_parse_scope.ml";;\n'
              'Miz3_binding_log.install !hol_dir;;\nMiz3_source_scope.install ();;\n'
              'Miz3_source_scope.track_syntax (fun () -> let s=Miz3_parse_scope.snapshot () in fun () -> Miz3_parse_scope.enter s);;\n'
              +source_simplifier_setup(runtime)+locals_setup+
              'Miz3_binding_log.auto_local_proofs:=true;;\nneeds "miz3/miz3_source_inventory.ml";;\n'+original_load(original)+
              ('Miz3_binding_log.require_local_sites ();;\n' if local_sites else '')+
              'let miz3_batch_bindings=Miz3_binding_log.bindings ();;\n'
              'let miz3_batch_files=List.sort_uniq compare (List.map (fun (i,_) -> List.nth (String.split_on_char \':\' i) 1) miz3_batch_bindings);;\n'
              'Miz3_source_inventory.write '+ml(original)+' (Miz3_source_inventory.collect miz3_batch_bindings miz3_batch_files);;\n'
              'needs "miz3/miz3_corpus_profile.ml";;\nneeds "miz3/miz3_source_spans.ml";;\n'
              +'Miz3_source_spans.write '+spans_root+' '+ml_list([entry])+' '+ml(original/'source-spans.tsv')+';;\n'+serve(original))
        reader_code=clean_fork('reader',reader)+original_load(reader)+'needs "miz3/miz3_hol_recheck.ml";;\n'+serve(reader)
        for folder,code in [(original,producer_code),(reader,reader_code)]:
            job=server.start(folder,code,'session')
            tasks[folder]=pool.submit(server.wait,job,loading=folder/'loaded',load_seconds=args.load_seconds)
        for folder in tasks:wait(folder/'ready',tasks[folder])
        traces=[dict(row.split('\t') for row in (p/'trace.tsv').read_text().splitlines()) for p in (original,reader)]
        for trace in traces:
            assert trace[entry]==md5(prefixes[entry] if prefixes else stock(entry)).hexdigest()
        assert traces[0]==traces[1]
        pids=[list(map(int,(p/'fork.tsv').read_text().split())) for p in (original,reader)]
        assert pids[0][0]==pids[1][0] and len(set(pids[0]+pids[1]))==3
        all_rows=dict(row.split('\t') for row in (original/'inventory.tsv').read_text().splitlines())
        inventory={i:dig for i,dig in all_rows.items() if i.split(':')[1]==entry}
        assert inventory
        requested=set(args.binding)
        if missing:=requested-inventory.keys():
            raise ValueError(f'Selected binding was not observed: {min(missing)}')
        ids=[ident for ident in inventory if not requested or ident in requested]
        inventory_digest=sha256(''.join(i+'\t'+val+'\n' for i,val in inventory.items()).encode()).hexdigest()
        signature_inputs=[pin,entry,inventory,table,args.batch_size]
        if compatibility:signature_inputs.append(compatibility)
        signature=sha256(json.dumps(signature_inputs,separators=(',',':')).encode()).hexdigest()
        attempted={}
        for archive in sorted(archives.glob('*.zip')):
            with ZipFile(archive) as sealed:
                meta=json.loads(sealed.read('profile.json'))
                if (meta.get('source_commit')!=pin or meta['profile']!=args.profile or
                        meta.get('source_prefix')!=prefix_receipt or
                        meta.get('source_compatibility')!=compatibility or
                        meta.get('shared_needs_in_order')!=args.initial_need or
                        any(sealed.read(name)!=table.encode() for name in
                            ('toolchain-runtime.tsv','reader-toolchain-runtime.tsv'))):
                    raise ValueError(f'Archive belongs to a different source or runtime: {archive}')
                saved=dict(row.split('\t',1) for row in sealed.read('inventory.tsv').decode().splitlines())
                disk=dict(row.split('\t',1) for row in sealed.read('disk.tsv').decode().splitlines())
                for ident in meta['selected_target_positions']:
                    if ident not in inventory or saved.get(ident)!=inventory[ident]:
                        raise ValueError(f'Original sequent differs in {archive}: {ident}')
                    state=disk.get(ident,'no independent check')
                    if attempted.get(ident)!='checked':attempted[ident]=state
        for directory in args.reuse_checked_from:
            for archive in sorted(directory.glob('*.zip')):
                with ZipFile(archive) as sealed:
                    meta=json.loads(sealed.read('profile.json'))
                    # A prefix replay through an upstream driver can carry
                    # this same pinned entry and its exact original sequents.
                    prefix=meta.get('ordinary_source_prefixes',{}).get(entry)
                    same_file=meta.get('roots')==[entry] or (prefix and
                        prefix.get('original_sha256')==sha256(stock(entry)).hexdigest())
                    if meta.get('source_commit')!=pin or not same_file:
                        raise ValueError(f'Prior archive belongs to a different source: {archive}')
                    saved=dict(row.split('\t',1) for row in sealed.read('inventory.tsv').decode().splitlines())
                    for row in sealed.read('disk.tsv').decode().splitlines():
                        ident,status=row.split('\t',1)
                        if status!='checked' or ident not in inventory or saved.get(ident)!=inventory[ident]:
                            continue
                        stem='proofs/'+md5(ident.encode()).hexdigest()
                        if md5(sealed.read(stem+'.sequent')).hexdigest()!=inventory[ident] or not sealed.read(stem+'.miz'):
                            raise ValueError(f'Invalid prior proof receipt in {archive}: {ident}')
                        attempted[ident]=status
        if attempted:
            print(entry,'reusing',len(attempted),'attempted positions with identical original sequents',flush=True)
        result=Counter(attempted[ident] for ident in ids if ident in attempted)
        request_number=0
        spans=(original/'source-spans.tsv').read_bytes()
        write(out/'source-spans.tsv',spans)
        if prefix_receipt:
            write(out/'source-prefixes.json',(json.dumps(prefix_receipt,indent=2)+'\n').encode())
        if compatibility:
            write(out/'source-compatibility.json',(json.dumps(compatibility,indent=2)+'\n').encode())
        span_rows=[line.split('\t') for line in spans.decode().splitlines()]
        for start,positions in source_batches(ids,args.batch_size,span_rows):
            group=[ident for ident in positions if ident not in attempted]
            if not group:continue
            key=sha256((signature+'\n'+'\n'.join(group)).encode()).hexdigest()[:20]
            target=archives/(key+'.zip')
            if target.exists():raise ValueError(f'Unexpected batch archive collision: {target}')
            batch=work/key;proofs=batch/'proofs';proofs.mkdir(parents=True)
            request(original,request_number,
                'run_miz3_development ~ids:'+ml_list(group)+' ~captured:miz3_batch_bindings ~priority_files:'+ml_list([entry])+
                ' '+ml(proofs)+' [] '+str(args.jobs)+' '+str(args.seconds)+'.;;\n',tasks[original])
            request(reader,request_number,'Miz3_hol_recheck.replay ~jobs:'+str(args.jobs)+' ~seconds:'+str(args.seconds)+
                    ' '+ml(proofs)+' '+ml(batch/'disk.tsv')+';;\n',tasks[reader])
            request_number+=1
            results={r[0]:r[1] for line in (proofs/'results.tsv').read_text().splitlines() if (r:=line.split('\t',3))}
            assert set(group)<=results.keys()
            disk=dict(row.split('\t',1) for row in (batch/'disk.tsv').read_text().splitlines())
            assert disk.keys()=={i for i,state in results.items() if state=='checked'}
            for i in disk:
                seq=(proofs/(md5(i.encode()).hexdigest()+'.sequent')).read_bytes()
                assert md5(seq).hexdigest()==all_rows[i]
            rows={i:all_rows[i] for i in results}
            if start==0:rows.update(inventory)
            (batch/'inventory.tsv').write_text(''.join(i+'\t'+dig+'\n' for i,dig in rows.items()))
            meta=dict(profile=args.profile,roots=[entry],scope='selected bindings',selected_target_positions=group,
                      source_commit=pin,ordinary_shared_parent=True,shared_needs_in_order=args.initial_need,
                      ordinary_forks_parent_and_child_pid=dict(producer=pids[0],reader=pids[1]),inventory_sha256=inventory_digest)
            if local_sites:meta['local_sites']=local_sites
            if start==0:
                if not prefixes:meta['complete_source_inventory']=entry
                (batch/'source-spans.tsv').write_bytes(spans)
            if prefix_receipt:
                meta['source_prefix']=prefix_receipt
                (batch/'source-prefixes.json').write_text(json.dumps(prefix_receipt,indent=2)+'\n')
            if compatibility:
                meta['source_compatibility']=compatibility
                (batch/'source-compatibility.json').write_text(json.dumps(compatibility,indent=2)+'\n')
            (batch/'profile.json').write_text(json.dumps(meta)+'\n')
            (batch/'loaded.tsv').write_text('' if prefixes else entry+'\n')
            if prefixes:
                (batch/'load-trace.tsv').write_text(''.join(f'{name}\t{digest}\n' for name,digest in
                                                          traces[0].items() if name!=entry))
            else:
                shutil.copyfile(original/'trace.tsv',batch/'load-trace.tsv')
            shutil.copyfile(shared,batch/'shared-first-need.tsv')
            for n in ('toolchain-runtime.tsv','reader-toolchain-runtime.tsv'):(batch/n).write_text(table)
            state='partial' if any(s not in ('declaration','checked') for s in results.values()) or set(disk.values())-{'checked'} else 'checked'
            (batch/'status.txt').write_text(state+'\n')
            if start==0:
                for p,n in [(original,'original'),(reader,'independent')]:compress(p/'session.log',batch/(n+'.log.gz'))
            archive_profile(batch,target)
            result.update(disk.get(ident,'no independent check') for ident in group)
            with (out/'progress.jsonl').open('a') as log:
                log.write(json.dumps(dict(profile=args.profile,archive=target.name,positions=len(group),results=Counter(disk.values())))+'\n')
            print(entry,start+len(positions),'/',len(ids),dict(Counter(disk.values())),flush=True)
            shutil.rmtree(batch)
        write(out/'run-finished.json',(json.dumps(dict(profile=args.profile,original_source=entry,original_bindings=len(inventory),
                   requested_bindings=len(ids),independent_results=result),indent=2)+'\n').encode())
    finally:
        for folder in tasks:(folder/'stop').touch()
        for folder,task in tasks.items():
            if not task.result() and (folder/'session.log').exists():write(out/(folder.name+'-error.txt'),(folder/'session.log').read_bytes()[-32000:])
        pool.shutdown()
        if (work/'reader.log').is_file() and not server.ready.exists():write(out/'shared-error.txt',(work/'reader.log').read_bytes()[-32000:])
        server.close()

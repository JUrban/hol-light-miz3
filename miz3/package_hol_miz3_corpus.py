#!/usr/bin/env python3
"""Collect native profiles, independent receipts, and outstanding work in one ZIP."""
import argparse
from collections import Counter, defaultdict
from contextlib import contextmanager
import hashlib
import json
from pathlib import Path
import re
import subprocess
from zipfile import ZipFile, ZIP_DEFLATED

from run_hol_miz3_corpus import upstream_plan, implementation_profile, inventoried_sources
from release_miz3_sources import RUNTIME
from miz3_proof_provenance import MANUAL, matches_export_receipt
from run_hol_miz3 import core_loads, source_window
from build_miz3_sources import invented_type_key


def timeout_receipts(budget, roots, log):
    files=budget.get('files')
    if files is None:
        file=budget.get('file') or (roots[0] if len(roots)==1 else None)
        if file is None:
            raise ValueError('Missing source for explicit timeout budget')
        files={file:budget['first_seconds']}
    pattern=rb'MIZ3_EXPLICIT_TIMEOUT_RETRY (?:file=([^\s]+) )?first=(\d+) second=(\d+) goal=([a-f0-9]{32})$'
    for source,first,second,goal in re.findall(pattern,log,re.M):
        possible=sorted(f for f,limits in files.items() if int(first) in limits)
        if source:
            file=source.decode()
            if file not in possible:
                raise ValueError('Timeout receipt outside the registered source budget: '+file)
        elif possible:
            # Earlier suite transcripts recorded the goal but omitted the path.
            file=possible[0] if len(possible)==1 else 'undetermined among '+' | '.join(possible)
        else:
            raise ValueError('Unknown original timeout in native transcript')
        if int(second)!=budget['retry_seconds']:
            raise ValueError('Incorrect retry allowance in native transcript')
        yield file,first.decode(),second.decode(),goal.decode()


@contextmanager
def scopes(path):
    if path.is_dir() and (path/'sealed-run.zip').is_file():
        path=path/'sealed-run.zip'
    if path.is_file():
        with ZipFile(path) as archive:
            members = set(archive.namelist())
            markers=('profile.json','proofs/results.tsv','stock-comparison/result.json','generator-evidence.tsv')
            if any(marker in members for marker in markers):
                yield [('',members,archive.read)]
                return
            # A compiler support file or a failed upstream load may have
            # no proof index. Retain its receipts when a release is a seed.
            groups={n[:-len(marker)]:set() for marker in markers for n in members
                    if n.endswith('/'+marker)}
            for name in members:
                parent=name.rpartition('/')[0]
                while parent:
                    prefix=parent+'/'
                    if prefix in groups:
                        groups[prefix].add(name[len(prefix):])
                        break
                    parent=parent.rpartition('/')[0]
            yield [(p,groups[p],lambda n,p=p:archive.read(p+n)) for p in sorted(groups)]
    else:
        members = {str(f.relative_to(path)) for f in path.rglob('*') if f.is_file()}
        yield [('',members,lambda n: (path/n).read_bytes())]


def included(name, interrupted=False):
    if re.fullmatch(r'native-replay-[01]-[^/]+\.ml',name):
        return True
    if name.startswith(('ordinary-declarations/', 'prior-originals/')) and name.endswith('.sequent'):
        return True
    if re.fullmatch(r'sequents/[0-9]+-[0-9]+\.sequent', name) or name in {
            'native-reproduction.ml', 'original-verifier-driver-prefix.ml',
            'original-tuple-observer.ml', 'original-load-diagnostic.txt'}:
        return True
    if name.startswith('stock-comparison/') or name in {
            'generator-evidence.tsv','comparison.tsv','source-comparisons.tsv','declaration-comparison.tsv','interruption.json','reader-interruption.json','original-loaded.ok','independent-loaded.ok','original-source-failure.json',
            'candidate-inventory.tsv','candidate-results.tsv','previous-bodies.tsv','first-reader.tsv',
            'matched-originals.tsv','recovery.json'}:
        return True
    if interrupted and (name.startswith('disk.tsv.parts/') or re.fullmatch(r'proofs/[0-9a-f]{32}\.tsv',name)):
        return True
    if name in {'cdd/provenance.json','cdd/cdd_cert_integer.py'} or re.fullmatch(r'cdd/[0-9]+\.(ine|rational|integer)',name):
        return True
    if name.startswith('proofs/'):
        return not re.fullmatch(r'proofs/[0-9a-f]{32}\.tsv',name) and not name.endswith('.tmp')
    return name in {'private-module-observer.ml','private-source-types.tsv','disk.tsv','toolchain-runtime.tsv','reader-toolchain-runtime.tsv','native-original-comparisons.tsv','native-checker-timing.tsv','native-checker-comparison.ml','edition-receipts.tsv','font-edition-normalized.ml','definition-repair.tsv','context.tsv','kernel-lookup.ml','shared-first-need.tsv','stock-position-checks.tsv','stock-position-observer.ml','disk-plan.json','independent-superseded.json','sources.json','inventory.tsv','loaded.tsv','load-trace.tsv','profile.json','source-spans.tsv','status.txt','dialect-prefix.ml','source-prefix.ml','source-prefixes.json','source-compatibility.json',
                    'original.exit.json','independent.exit.json','driver-prefix.ml','run.json','original.log','original.log.gz','independent.log','independent.log.gz','producer.log','checker.log','paths.tsv','unresolved.tsv','upstream-exceptions.tsv','native-countermodel.txt','interactive-test-source.ml','interactive-test-check.json','interactive-test.log',
                    'prefix-positions.tsv','prefix-load.log','prefix-source.json','native-replay-positions.tsv','native-reader.ml','native-replay-source.ml',
                    'native-original-file.sha256'}

def upstream_reference(name):
    source=name.removeprefix('source/')
    group=source.split('/',1)[0]
    if source=='RichterHilbertAxiomGeometry/thmFontHilbertAxiom.ml':
        return 'RichterHilbertAxiomGeometry/README','The file contains interactive templates and a printed Unicode theorem list.'
    if group=='TacticTrace' and not source.startswith('TacticTrace/examples/'):
        return 'TacticTrace/README.md','The trace build uses OCaml 5.4.0 and the compiled HOL module. The two example developments have separate ordinary HOL proof checks.'
    if group=='Proofrecording':
        return 'Proofrecording/README','The file belongs to the alternate proof-object build and its Coq export tools.'
    if group=='ProofTrace':
        return 'ProofTrace/README','The recording implementation uses the kernel changes in ProofTrace/fusion.ml.diff.'
    if group=='pa_j':
        return 'pa_j/README','The source provides the HOL quotation lexer for the indicated OCaml and Camlp5 versions.'
    if group=='update_database':
        return 'update_database/chooser.sh','The upstream shell script chooses a database implementation for the OCaml compiler version.'
    if group=='mcp':
        return 'mcp/README.md','The source provides the interactive proof-search server with HOL session helpers.'
    if group=='miz3' and implementation_profile(name):
        return 'miz3/README','The file implements the native Miz3 checker or its tactic script reader.'
    return None


def source_presentations(tree):
    reference=tree/'miz3-reference'
    selected={}
    with ZipFile(reference/'original-sequents.zip') as originals:
        for line in (reference/'correspondence.jsonl').read_text().splitlines():
            row=json.loads(line)
            ident=row['selector']
            key=hashlib.md5(ident.encode()).hexdigest()
            seq=hashlib.sha256(originals.read(key+'.sequent')).hexdigest()
            selected[ident]=(row['proof_sha256'],seq,row.get('kernel_rule',''),row.get('presentation','other checked export'))
    return selected


def native_original_check(root, pin, run, metadata, read, names, rows, results, disk, inventory):
    """Verify the archived quotes are the bytes evaluated by the ordinary source loader."""
    file = metadata['source']
    original = subprocess.check_output(['git', 'show', pin + ':' + file], cwd=root)
    digest = hashlib.sha256(original).hexdigest()
    required = {'native-reader.ml', 'independent.log', 'independent-loaded.ok', 'native-original-file.sha256'}
    if (digest != metadata['original_sha256'] or not required <= names or
            read('native-original-file.sha256').decode().strip() != digest):
        raise ValueError(f'Original native source receipt differs in {run}')
    positions = set()
    end = 0
    native_results = {i for i, status, flags, _ in results if status == 'checked' and 'upstream-miz3' in flags.split(',')}
    for row in rows('native-replay-positions.tsv'):
        selector, start, stop, expression_digest = row.split('\t')
        start, stop = int(start), int(stop)
        stem = 'proofs/' + hashlib.md5(selector.encode()).hexdigest()
        quotation = re.fullmatch(rb'thm\s+`;(.*)`', original[start:stop], re.S)
        binding = selector.rsplit(':', 2)[1].encode()
        if (selector in positions or not selector.startswith('@binding:' + file + ':') or
                not end <= start < stop <= len(original) or quotation is None or
                not re.search(rb'\blet\s+' + re.escape(binding) + rb'\s*=\s*$', original[:start]) or
                quotation[1] != read(stem + '.miz') or
                hashlib.sha256(original[start:stop]).hexdigest() != expression_digest or
                inventory.get(selector) != hashlib.md5(read(stem + '.sequent')).hexdigest()):
            raise ValueError(f'Native quotation differs from the original source at {selector}')
        positions.add(selector)
        end = stop
    if (len(positions) != metadata['positions'] or positions != native_results or
            disk != dict.fromkeys(positions, 'checked')):
        raise ValueError(f'Incomplete original native proof inventory in {run}')
    return (file, digest, len(positions), run + 'native-replay-positions.tsv',
            run + 'native-reader.ml', run + 'independent.log', run + 'disk.tsv')


def pack(root, output, inputs, spans=None, replays=(), *, source_tree=None):
    selected=source_presentations(source_tree) if source_tree is not None else {}
    selected_members={}
    exporter_receipts=set()
    profiles, tracked = upstream_plan(root)
    entry_names=defaultdict(list)
    for name,roots in profiles.items():
        # Empty roots identify no source file. Core samples must never be
        # credited to an unrelated shell/build recipe with no HOL entry.
        if roots:
            entry_names[tuple(roots)].append(name)
    work, sealed, observations = [], defaultdict(list), []
    for path in inputs:
        if path.is_dir() and (path/'archives').is_dir():
            for arch in sorted((path/'archives').glob('*.zip')):
                work.append((path.name+'/'+arch.stem, arch))
        elif path.is_file() or (path/'disk.tsv').is_file():
            work.append((path.stem, path))
    pin = subprocess.check_output(['git','-C',root,'rev-parse','HEAD'],text=True).strip()
    # Early suite drivers observed the extended checker while loading make.ml.
    # A binding introduced there has no corresponding theorem in the HOL pin.
    checker_path='miz3/miz3.ml'
    stock_checker=subprocess.check_output(['git','-C',root,'show',pin+':'+checker_path])
    stock_names=set(re.findall(rb"[A-Za-z_][A-Za-z_0-9']*",stock_checker))
    checker_additions=set(re.findall(rb"(?m)^let ([A-Za-z_][A-Za-z_0-9']*)\s*=",
                                     (root/checker_path).read_bytes()))-stock_names
    checker_observations=[]
    successes, declared, failed = defaultdict(list), set(), defaultdict(list)
    upstream_proofs = []
    original_native_checks = []
    upstream_errors = []
    stock_comparisons = []
    timed_retries = []
    editions = []
    generators = []
    declaration_sources = []
    prefix_positions = []
    inventories, accounted = defaultdict(set), set()
    batch_targets = defaultdict(set)
    file_inventories = defaultdict(set)
    full_driver_inventories = set()
    load_evidence = defaultdict(set)
    tmp = output.with_suffix('.partial')
    with ZipFile(tmp,'w',ZIP_DEFLATED,compresslevel=5) as z:
        run_members = {}
        for tag,path in work:
            with scopes(path) as sections:
                for prefix,names,read in sections:
                    # Preserve evidence links when seeding from a released corpus.
                    run = prefix if prefix.startswith('runs/') else 'runs/'+tag+'/'+prefix
                    interrupted = ('interruption.json' in names or 'reader-interruption.json' in names
                                   or 'proofs/results.tsv' not in names)
                    retained = {name for name in names if included(name, interrupted=interrupted)}
                    if run in run_members:
                        if retained != run_members[run] or any(z.read(run+n) != read(n) for n in retained):
                            raise ValueError('Conflicting evidence for a run supplied by an earlier corpus: '+run)
                        continue
                    run_members[run] = retained
                    for n in sorted(retained):
                        z.writestr(run+n,read(n))
                    def rows(n):
                        return read(n).decode().splitlines() if n in names else []
                    for row in rows('generator-evidence.tsv'):
                        generators.append(tuple(row.split('\t')))
                    report='stock-comparison/result.json'
                    if report in names:
                        result=json.loads(read(report))
                        original=read('stock-comparison/original.sequent')
                        if hashlib.sha256(original).hexdigest()!=result['stock_sequent_sha256']:
                            raise ValueError('Stock checker sequent digest mismatch in '+run)
                        stock_comparisons.append((result['selector'],result['stock_sequent_sha256'],
                                                 result['original_miz3_quotation_sha256'],run+report))
                    for row in rows('upstream-exceptions.tsv'):
                        file,line,binding,reason,detail=row.split('\t')
                        upstream_errors.append((file,line,binding,reason,detail,run+'original.log'))
                    disk = dict(line.split('\t',1) for line in rows('disk.tsv'))
                    if 'edition-receipts.tsv' in names:
                        spec=json.loads(read('profile.json'))
                        normalized=read(spec['normalized_member'])
                        source,companion=spec['source'],spec['companion']
                        if (source not in tracked or companion not in tracked or
                                hashlib.sha256((root/source).read_bytes()).hexdigest()!=spec['source_sha256'] or
                                hashlib.sha256((root/companion).read_bytes()).hexdigest()!=spec['companion_sha256'] or
                                hashlib.sha256(normalized).hexdigest()!=spec['normalized_sha256']):
                            raise ValueError('Equivalent source edition digest mismatch in '+run)
                        editions.append((spec,rows('edition-receipts.tsv'),run))
                    if 'stock-position-checks.tsv' in names:
                        for line in rows('stock-position-checks.tsv'):
                            ident,sequent_digest,proof_digest=line.split('\t')
                            stem='proofs/'+hashlib.md5(ident.encode()).hexdigest()
                            if (disk.get(ident)!='checked' or
                                    hashlib.sha256(read(stem+'.sequent')).hexdigest()!=sequent_digest or
                                    hashlib.sha256(read(stem+'.miz')).hexdigest()!=proof_digest):
                                raise ValueError(f'Native source-position check differs at {ident}')
                            stock_comparisons.append((ident,sequent_digest,proof_digest,run+'stock-position-checks.tsv'))
                    if 'prefix-positions.tsv' in names:
                        spec=json.loads(read('prefix-source.json'))
                        for line in rows('prefix-positions.tsv'):
                            ident,state=line.split('\t')
                            if state!='checked' or disk.get(ident)!='checked' or 'prefix-load.log' not in names:
                                raise ValueError(f'Incomplete prefix receipt at {ident}')
                            file=ident.split(':')[1]
                            prefix_positions.append((ident,file,spec['files'][file],run+'prefix-load.log'))
                    results = [line.split('\t') for line in rows('proofs/results.tsv')]
                    inventory = dict(line.split('\t',1) for line in rows('inventory.tsv'))
                    if {'original-loaded.ok', 'original.exit.json'} <= names:
                        outcome = json.loads(read('original.exit.json'))
                        code = outcome.get('exit_code')
                        if outcome.get('source_loaded') and outcome.get('state') == 'child exited' and code:
                            recorded = {row[0] for row in results}
                            for ident in inventory.keys() - recorded:
                                member = 'proofs/' + hashlib.md5(ident.encode()).hexdigest() + '.sequent'
                                if member in names:
                                    if hashlib.md5(read(member)).hexdigest() != inventory[ident]:
                                        raise ValueError(f'Interrupted original sequent differs at {ident} in {run}')
                                    results.append((ident, 'producer_interrupted',
                                                    f'original proof producer exited with status {code}', ''))
                    checker_only=set()
                    if 'profile.json' in names:
                        meta = json.loads(read('profile.json'))
                        for file, receipt in meta.get('ordinary_source_prefixes', {}).items():
                            if 'original_window' not in receipt:
                                continue
                            original = subprocess.check_output(['git', 'show', pin + ':' + file], cwd=root)
                            window = source_window(original, *receipt['original_window'])
                            trace = dict(line.split('\t', 1) for line in rows('load-trace.tsv'))
                            if (meta.get('source_commit') != pin or meta['roots'] != [file] or
                                    hashlib.sha256(original).hexdigest() != receipt['original_sha256'] or
                                    len(window) != receipt['bytes'] or
                                    hashlib.sha256(window).hexdigest() != receipt['prefix_sha256'] or
                                    ('checked' in disk.values() and trace.get(file) != hashlib.md5(window).hexdigest())):
                                raise ValueError(f'Original source window receipt differs in {run}')
                        if context := meta.get('source_window_context'):
                            file = context['file']
                            need = meta['shared_first_need']
                            original = subprocess.check_output(['git', 'show', pin + ':' + file], cwd=root)
                            dependency = subprocess.check_output(['git', 'show', pin + ':' + need], cwd=root)
                            witness = ['ordinary-parent', file, hashlib.md5(original).hexdigest(),
                                       need, hashlib.md5(dependency).hexdigest()]
                            if (meta.get('source_commit') != pin or
                                    hashlib.sha256(original).hexdigest() != context['sha256'] or
                                    ('checked' in disk.values() and not any(
                                        row.split('\t')[:5] == witness for row in rows('shared-first-need.tsv')))):
                                raise ValueError(f'Original source window context differs in {run}')
                        if native_check := meta.get('native_original_file_check'):
                            if meta['roots'] != [native_check['source']]:
                                raise ValueError(f'Unexpected original native source roots in {run}')
                            original_native_checks.append(native_original_check(root, pin, run, native_check,
                                                                                read, names, rows, results, disk, inventory))
                        profile = meta['profile']
                        if profile=='miz3/make-test' and 'original.log' in names:
                            candidates=[i for i in inventory if i.startswith('@binding:'+checker_path+':')
                                        and i.rsplit(':',2)[1].encode() in checker_additions]
                            if candidates:
                                log=read('original.log')
                                for ident in candidates:
                                    name=ident.rsplit(':',2)[1].encode()
                                    if b'val '+name+b' :' in log and disk.get(ident)!='checked':
                                        checker_only.add(ident)
                                        checker_observations.append((ident,inventory.pop(ident),pin,run+'original.log'))
                        if meta.get('source_mode')=='original hol_lib.ml bootstrap':
                            file,=meta['roots']
                            if profile!='core/'+file or file not in core_loads(root):
                                raise ValueError('Unrecognized bootstrap source in '+run)
                            profiles.setdefault(profile,[file])
                        budget=meta.get('explicit_timeouts')
                        if budget:
                            for phase in ('original','independent'):
                                log=phase+'.log'
                                if log not in names:continue
                                allowance=meta.get('original_explicit_timeouts',budget) if phase=='original' else budget
                                for file,first,second,goal in timeout_receipts(allowance,meta['roots'],read(log)):
                                    timed_retries.append((file,phase,first,second,goal,run+log))
                        # Early focused runs used source/<path> even when the
                        # upstream test recipe already named that entry.
                        aliases=entry_names[tuple(meta['roots'])]
                        if profile not in profiles and len(aliases)==1:
                            profile=aliases[0]
                        state = read('status.txt').decode().strip()
                        if state=='independent load failed' and 'independent-superseded.json' in names and not rows('proofs/checked.tsv'):
                            state='redundant source reload retired'

                        if not profiles.get(profile) and state.startswith('missing'):
                            state = 'upstream build recipe'
                        elif state=='missing upstream load target' and meta['roots']!=profiles.get(profile):
                            state = 'corrected upstream target pending'
                        if state == 'checked' and (any(s not in ('declaration','checked') for _,s,_,_ in results)
                                                   or any(s!='checked' for s in disk.values())):
                            state = 'partial'
                        if (meta.get('scope')=='selected bindings' or meta.get('resumed_proof_from')) and state in ('checked','partial'):
                            state = 'selected bindings '+state
                        # A full source run can finish loading and enumerating its
                        # bindings before a proof worker or the independent reader
                        # stops. Its inventory remains evidence of outstanding work.
                        if (inventory and not meta.get('scope') and not meta.get('resumed_proof_from')
                                and meta.get('roots') and set(meta['roots']) <=
                                {line.split('\t')[0] for line in rows('load-trace.tsv')}):
                            full_driver_inventories.add(profile)
                        inventories[profile].update(inventory.items())
                        if meta.get('inventory_sha256') and meta.get('selected_target_positions'):
                            # Batches may be archived in any order. Keep the original
                            # sequent for every requested position across all batches.
                            for ident in meta['selected_target_positions']:
                                batch_targets[profile].add((ident,inventory[ident]))
                        sealed[profile].append((state,run))
                    if 'disk.tsv' in names:
                        if 'profile.json' in names and 'inventory.tsv' in names:
                            full=inventoried_sources(meta,rows('loaded.tsv'))
                            for file in full:
                                file_inventories.setdefault(file,set())
                            for ident,digest in inventory.items():
                                file=ident.split(':')[1]
                                if file in full:file_inventories[file].add((ident,digest))
                        for file in rows('loaded.tsv'):
                            load_evidence[file].add(run+'loaded.tsv')
                        for trace in rows('load-trace.tsv'):
                            file,digest=trace.split('\t')
                            if file not in tracked or not re.fullmatch('[a-f0-9]{32}',digest):
                                raise ValueError(f'Invalid source-load receipt in {run}')
                            load_evidence[file].add(run+'load-trace.tsv')
                    for row in rows('source-comparisons.tsv')[1:]:
                        ident,comparison,old_hash,new_hash=row.split('\t')
                        filename=hashlib.md5(ident.encode()).hexdigest()+'.sequent'
                        current=read('proofs/'+filename)
                        if (hashlib.sha256(current).hexdigest()!=new_hash or
                                inventory.get(ident)!=hashlib.md5(current).hexdigest()):
                            raise ValueError(f'Original source comparison differs at {ident} in {run}')
                        if comparison=='identical' and old_hash==new_hash:continue
                        if comparison!='bijective invented type renaming':
                            raise ValueError(f'Unknown source comparison at {ident} in {run}')
                        prior=read('prior-originals/'+filename)
                        if (hashlib.sha256(prior).hexdigest()!=old_hash or b'\n' in prior or
                                b'\n' in current or invented_type_key(prior)!=invented_type_key(current)):
                            raise ValueError(f'Different referenced original at {ident} in {run}')
                    compared={}
                    for row in rows('declaration-comparison.tsv')[1:]:
                        ident,observed,digest,entry,registry=row.split('\t')
                        name=ident.rsplit(':',2)[-2]
                        member='ordinary-declarations/'+name+'.sequent'
                        raw=read(member)
                        if (ident in compared or hashlib.md5(raw).hexdigest()!=observed or
                                inventory.get(ident)!=observed or hashlib.sha256(raw).hexdigest()!=digest or
                                entry not in meta.get('roots',[])):
                            raise ValueError(f'Invalid independent declaration comparison for {ident} in {run}')
                        compared[ident]=(raw,run+member,registry)
                    declaration_ids={i for i,state,_,_ in results if state=='declaration' and
                                     'proofs/'+hashlib.md5(i.encode()).hexdigest()+'.sequent' in names}
                    if not compared.keys()<=declaration_ids:
                        raise ValueError('Unmatched independent declaration comparison in '+run)
                    for ident,source,info,_ in results:
                        independent = disk.get(ident,'')
                        observations.append((ident,run,source,independent,info))
                        if ident in checker_only:continue
                        if source=='declaration':
                            declared.add(ident)
                            member='proofs/'+hashlib.md5(ident.encode()).hexdigest()+'.sequent'
                            if member in names:
                                raw=read(member)
                                if ident in inventory and hashlib.md5(raw).hexdigest()!=inventory[ident]:
                                    raise ValueError(f'Declaration sequent differs from original inventory: {ident}')
                                ordinary,receipt,registry=compared.pop(ident,(raw,'',''))
                                if raw!=ordinary:raise ValueError(f'Declaration differs in ordinary HOL: {ident}')
                                declaration_sources.append((ident,info,hashlib.sha256(raw).hexdigest(),run+member,receipt,registry))
                            if ident in inventory:
                                accounted.add((ident,inventory[ident]))
                        elif source=='checked' and independent=='checked':
                            stem = 'proofs/'+hashlib.md5(ident.encode()).hexdigest()
                            sequent = read(stem+'.sequent')
                            accounted.add((ident,hashlib.md5(sequent).hexdigest()))
                            seqhash = hashlib.sha256(sequent).hexdigest()
                            if stem+'.miz' not in names:
                                raise ValueError(f'Missing checked proof {run+stem}')
                            member=run+stem+'.miz'
                            successes[ident].append((member,seqhash))
                            receipt=stem+'.exported.tsv'
                            eligible=receipt in names and not (set(info.split(',')) & MANUAL)
                            if ident in selected and (ident not in selected_members or
                                                      (eligible and ident not in exporter_receipts)):
                                proof_hash,original_hash,rule,_=selected[ident]
                                actual_rule=read(stem+'.rule').decode().strip() if stem+'.rule' in names else ''
                                if seqhash==original_hash and rule==actual_rule:
                                    body=read(stem+'.miz')
                                    if hashlib.sha256(body).hexdigest()==proof_hash:
                                        confirmed=eligible and matches_export_receipt(read(receipt),ident,body,sequent)
                                        if confirmed:exporter_receipts.add(ident)
                                        if confirmed or ident not in selected_members:
                                            selected_members[ident]=member
                            if 'upstream-miz3' in info.split(','):
                                upstream_proofs.append((ident,run+stem+'.miz',seqhash))
                        else:
                            failed[ident].append((source,independent,run,info))
        def table(name, header, rows):
            z.writestr(name,'\t'.join(header)+'\n'+''.join('\t'.join(map(str,row))+'\n' for row in rows))
        if source_tree is not None:
            missing=selected.keys()-selected_members.keys()
            if missing:raise ValueError('Missing source-matched checked proof: '+min(missing))
            table('source-proofs.tsv',['selector','proof','sequent_sha256','proof_sha256','presentation'],
                  [(i,selected_members[i],selected[i][1],selected[i][0],selected[i][3]) for i in sorted(selected)])
            for ident,member in selected_members.items():
                successes[ident].sort(key=lambda row:row[0]!=member)
        table('proof-index.tsv',['selector','proof','sequent_sha256'],
              [(i,p,h) for i in sorted(successes) for p,h in successes[i]])
        for file,first,last,name,digest,expr,signature,log in generators:
            src=(root/file).read_bytes()
            if hashlib.sha256(src).hexdigest()!=digest or src[int(first):int(last)]!=expr.encode():
                raise ValueError('Different source for proof generator '+name)
            if signature.encode() not in z.read(log).splitlines():
                raise ValueError('Missing source type receipt for proof generator '+name)
        table('declaration-sequents.tsv',['selector','constructor','sequent_sha256','canonical_sequent','ordinary_source_sequent','registry'],sorted(declaration_sources))
        table('proof-generators.tsv',['file','original_start','original_end','enclosing_binding','original_sha256',
              'original_call','observed_OCaml_signature','original_HOL_run'],sorted(set(generators)))
        local_proofs={i for i in successes if i.rsplit(':',2)[-2].rsplit('.',1)[-1].startswith('__miz3_local_')}
        table('local-proofs.tsv',['selector','proof','sequent_sha256'],
              [(i,p,digest) for i in sorted(local_proofs) for p,digest in successes[i]])
        table('upstream-miz3.tsv',['selector','original_quotation','sequent_sha256'],sorted(upstream_proofs))
        table('native-original-source-checks.tsv',
              ['file','original_sha256','positions','positions_file','loader','transcript','proof_receipt'],
              sorted(original_native_checks))
        for ident,digest,proof_digest,report in stock_comparisons:
            if not any(seq==digest and hashlib.sha256(z.read(member)).hexdigest()==proof_digest
                       for member,seq in successes[ident]):
                raise ValueError('Stock checker comparison lacks an independent proof at '+ident)
        table('stock-comparisons.tsv',['selector','stock_sequent_sha256','upstream_proof_sha256','report'],stock_comparisons)
        edition_rows=[]
        for spec,records,run in editions:
            ids=set()
            for row in records:
                name,line,first,last,ident,kind,md5sum,seq,proof=row.split('\t')
                if ident in ids or (ident,md5sum) not in accounted:
                    raise ValueError('Missing canonical binding for equivalent source: '+ident)
                ids.add(ident)
                if kind=='upstream-miz3' and not any(s==seq and hashlib.sha256(z.read(p)).hexdigest()==proof
                                                     for p,s in successes.get(ident,())):
                    raise ValueError('Missing native proof for equivalent source: '+ident)
            if len(ids)!=spec['bindings']:
                raise ValueError('Incomplete equivalent source inventory in '+run)
            edition_rows.append((spec['source'],spec['companion'],str(spec['matched_native_quotations']),
                                 str(spec['matched_declarations']),spec['normalized_sha256'],
                                 run+spec['normalized_member'],run+'edition-receipts.tsv'))
        table('source-editions.tsv',['file','companion','native_proofs','declarations','normalized_sha256',
                                    'normalized_file','binding_receipts'],edition_rows)
        table('explicit-timing-retries.tsv',['file','phase','original_seconds','retry_seconds','goal_digest','run_log'],timed_retries)
        table('source-exceptions.tsv',['file','line','binding','cause','original_checker_diagnostic','run_log'],sorted(upstream_errors))
        table('prefix-positions.tsv',['selector','file','rewritten_sha256','run_log'],sorted(prefix_positions))
        repeated=set()
        for replay in replays:
            data=replay.read_text()
            for record in data.splitlines():
                selector,result=record.split('\t',1)
                if selector not in successes:
                    raise ValueError(f'Additional replay has no archived source proof: {selector}')
                if result=='checked':repeated.add(selector)
            z.writestr('additional-replays/'+replay.name,data)
        table('checker-implementation-bindings.tsv',['selector','observed_sequent_md5','upstream_commit','observed_binding_log'],
              sorted(checker_observations))
        table('attempts.tsv',['selector','run','producer','independent_checker','detail'],sorted(observations))
        unresolved = sorted(set(failed)-set(successes)-declared)
        table('outstanding-bindings.tsv',['selector','producer','independent_checker','run','detail'],
              [(i,*s) for i in unresolved for s in failed[i]])
        if spans is not None:
            candidates=[]; parse_errors=[]
            for row in spans.read_text().splitlines():
                fields=row.split('\t')
                if fields[0]=='!':
                    if fields[1] not in ('tactic-tail','forwarded'):
                        parse_errors.append((fields[1],' '.join(fields[2:])))
                    continue
                file,line,column,name,start,end=fields[:6]
                if not name.startswith('__miz3_expression_'):continue
                selector=f'@binding:{file}:{line}:{column}:{name}:0'
                result=('checked' if selector in successes else
                        'observed failure' if selector in failed else
                        'declaration' if selector in declared else 'candidate')
                candidates.append((file,line,column,start,end,selector,result))
            table('anonymous-expressions.tsv',['file','line','column','byte_start','byte_end','selector','status'],sorted(candidates,key=lambda r:(r[0],int(r[1]),int(r[2]))))
            table('syntax-scan-issues.tsv',['file','parser_report'],sorted(parse_errors))
        reached={f for f,items in file_inventories.items() if items<=accounted}
        listing, missing = [], []
        for name,roots in profiles.items():
            observed = sealed.get(name,[])
            gaps = inventories[name] - accounted
            missing.extend((name,ident,digest) for ident,digest in sorted(gaps))
            if any(s=='checked' or s=='partial' and inventories[name] for s,_ in observed):
                state = 'partial' if gaps else 'checked'
            elif any(s=='checked equivalent source edition' for s,_ in observed):
                state='checked equivalent source edition'
            elif any(s=='upstream source error reproduced' for s,_ in observed):
                state='upstream source error reproduced'
            elif name in full_driver_inventories and gaps and inventories[name] & accounted:
                state='partial'
            elif batch_targets[name]:
                state = 'selected bindings partial' if batch_targets[name]-accounted else 'selected bindings checked'
            elif any(s in ('selected bindings checked','selected bindings partial') for s,_ in observed):
                state = 'selected bindings partial' if gaps else 'selected bindings checked'
            elif observed:
                state = observed[-1][0]
            else:
                if roots and all(r in reached for r in roots):
                    state='loaded as dependency'
                elif roots and all(r in load_evidence for r in roots):
                    state='source load observed; binding coverage pending'
                else:
                    state='pending'
            if not observed and implementation_profile(name):
                state=implementation_profile(name)
            listing.append((name,state,'|'.join(roots),'|'.join(run for _,run in observed)))
        table('profiles.tsv',['profile','status','entry_files','runs'],listing)
        evidence=[]
        for name,state,files,runs in listing:
            reference=upstream_reference(name)
            if reference:
                document,reason=reference
                digest=hashlib.sha256((root/document).read_bytes()).hexdigest()
                evidence.append((name,state,document,digest,reason,runs))
        table('profile-evidence.tsv',['profile','status','upstream_reference','reference_sha256','detail','runs'],evidence)
        table('outstanding-profile-sequents.tsv',['profile','selector','original_sequent_md5'],missing)
        def by_file(selectors):
            return Counter(i.split(':')[1] for i in selectors)
        proof_counts, decl_counts, open_counts = map(by_file,(successes,declared,unresolved))
        entries = defaultdict(list)
        for profile,status,roots,archives in listing:
            for file in roots.split('|'):
                entries[file].append(profile+'='+status)
        table('source-coverage.tsv',['file','checked_proof_bindings','observed_declarations',
              'observed_unresolved_bindings','successful_load_inventory','entry_profiles'],
              [(f,proof_counts[f],decl_counts[f],open_counts[f],'|'.join(sorted(load_evidence[f])),
                '|'.join(entries[f])) for f in tracked])
        z.writestr('tracked-sources.txt',''.join(f+'\n' for f in tracked))
        for filename in RUNTIME:
            z.write(root/'miz3'/filename,'hol-light/miz3/'+filename)
        count = dict(commit=pin,checked_selectors=len(successes),checked_source_editions=len(edition_rows),checked_local_proofs=len(local_proofs),
                     upstream_native_proofs=len({row[0] for row in upstream_proofs}),
                     anonymous_expression_proofs=sum(i.rsplit(':',2)[-2].startswith('__miz3_expression_') for i in successes),checked_source_files=len({i.rsplit(':',4)[0] for i in successes}),
                     additional_replay_successes=len(repeated),declarations=len(declared),observed_unresolved_selectors=len(unresolved),
                     upstream_and_supplemental_profiles=len(listing),profiles_with_archived_attempts=len(set(sealed)&set(profiles)),
                     profile_statuses=dict(Counter(row[1] for row in listing)))
        z.writestr('summary.json',json.dumps(count,indent=2)+'\n')
        z.writestr('README.md',f"""# Checked HOL Light Miz3 proofs

This snapshot has {len(successes):,} distinct proof bindings from HOL Light commit `{pin}`. Each counted proof passed the producer's Miz3 check and was read again from disk in an independent HOL process. The checker compared all hypotheses and the conclusion to the original, up to renaming bound term variables.

In a paired source release, `source-proofs.tsv` points directly to the chosen proof text for each source position. The proof and original-sequent digests match the source tree. `proof-index.tsv` also lists earlier independently checked renderings, with the source version first when available. In `attempts.tsv` each source result appears alongside its disk result. The {len(unresolved)} selectors in `outstanding-bindings.tsv` have a recorded failure and no successful proof or declaration in this snapshot. Context-specific failures remain visible in the attempts table even when another run succeeded.

`profiles.tsv` inventories the upstream test targets and supplemental source candidates. A checked profile can reuse earlier independent proof receipts for exactly matching source selectors and sequent digests. A source load can also complete with zero new theorem bindings. An upstream build recipe may require a separate tool or non-OCaml driver. Pending profiles have no completed attempt in this snapshot.

To reproduce the proofs, build the pinned upstream checkout in OCaml 4.14 and copy the supplied `hol-light/miz3/` files into it. Load the original development in HOL (see the run's `profile.json`, `run.json` or source inventory), then load `miz3/miz3_hol_recheck.ml`. Invoke `Miz3_hol_recheck.replay ~jobs:2 ~seconds:240 "/absolute/path/to/run/proofs" "/tmp/check.tsv";;`. For a prefix-specific profile, load its archived `replay_driver` in the pinned checkout. An optional `.rule` file records the HOL inference that converts a checked implication into the original open sequent. `anonymous-expressions.tsv`, when present, distinguishes known source calls from independently checked proofs. The per-run `proofs/checked.tsv` gives prerequisite order. The companion source release embeds proved text in the original OCaml files. For an alternate source edition, `source-editions.tsv` links the normalized ML source and receipts for its individual bindings to their canonical proofs.
""")
    with ZipFile(tmp) as z:
        if z.testzip() is not None or len(z.namelist())!=len(set(z.namelist())):
            raise ValueError('invalid ZIP or duplicate member')
    tmp.replace(output)
    print(json.dumps(count,indent=2))


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--root',type=Path,default=Path(__file__).resolve().parents[1])
    p.add_argument('--out',type=Path,required=True)
    p.add_argument('--source-tree',type=Path,help='match the preferred standalone proofs to this rewritten HOL source tree')
    p.add_argument('--spans',type=Path,help='HOL source-span inventory for the anonymous-expression coverage table')
    p.add_argument('--replay',type=Path,action='append',default=[],help='additional completed independent replay TSV')
    p.add_argument('inputs',type=Path,nargs='+')
    args=p.parse_args()
    pack(args.root.resolve(),args.out.resolve(),args.inputs,args.spans,args.replay,source_tree=args.source_tree)

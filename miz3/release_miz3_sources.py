#!/usr/bin/env python3
"""Package a pinned HOL tree with checked in-place Miz3 bodies and a change map."""
import argparse
import csv
from io import StringIO
import gzip
from collections import Counter, defaultdict
from hashlib import sha256
import json
from pathlib import Path
import re
import stat
import subprocess
import tarfile
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED

from miz3_proof_sites import read_scan, compare_sites
from miz3_proof_provenance import (ARCHIVE_MATCH_METHOD, FILE_MEMBER as PROVENANCE_FILES,
                                   HISTORY_MEMBER as PROVENANCE_HISTORY, METHOD_MEMBER as PROVENANCE_METHOD,
                                   PROOF_MEMBER as PROVENANCE_PROOFS, ProofProvenance)
from miz3_typing_stats import HISTORY_MEMBER, REPORTS, TypingStats
from verify_miz3_sources import checked_window_selectors, returned_source_files

RUNTIME = ('miz3.ml miz3_of_hol.ml miz3_readable.ml miz3_readable_list.ml miz3_of_hol_input.ml miz3_binding_log.ml miz3_private_modules.ml '
           'miz3_source_inventory.ml miz3_source_scope.ml miz3_parse_scope.ml miz3_source_expression.ml miz3_shared_context.ml miz3_hol_history.ml miz3_hol_driver.ml miz3_hol_batch.ml '
           'miz3_hol_recheck.ml miz3_proof_calls.ml miz3_proof_sites.py miz3_native_positions.py miz3_hol_jobs.ml miz3_inline.ml miz3_source_spans.ml '
           'miz3_warm_worker.ml miz3_corpus_profile.ml test_hol_import.ml test_source_sequents.py test_partial_producer.py test_partial_reader.py '
           'test_proof_provenance.py test_source_settings.ml '
           'run_hol_miz3.py run_hol_miz3_corpus.py run_hol_miz3_batches.py hol_miz3_worker.py miz3_dmtcp.py build_miz3_sources.py '
           'verify_miz3_sources.py verify_miz3_corpus.py release_miz3_sources.py miz3_typing_stats.py miz3_proof_provenance.py '
           'package_hol_miz3_corpus.py cdd_cert_integer.py HOL_IMPORT.md').split()
CHECKER_RUNTIME = ('miz3.ml', 'miz3_inline.ml', 'miz3_hol_recheck.ml', 'miz3_hol_jobs.ml', 'miz3_source_inventory.ml')


def audit_preservation(old, new, records):
    spans=sorted({(*r['original'],*r['rewritten']) for r in records})
    old_end=new_end=0
    for a,b,x,y in spans:
        if a<old_end or x<new_end or old[old_end:a]!=new[new_end:x]:
            raise ValueError(f'changed bytes outside proof at {records[0]["file"]}:{a}')
        old_end=b;new_end=y
    if old[old_end:]!=new[new_end:]:raise ValueError(records[0]['file'])


def proof_text(source, row):
    start,end=row['rewritten']
    expression=source[start:end]
    selector=json.dumps(row['selector']).encode()
    pattern=re.escape(selector)+rb'[,\s]+\{(mizz*)\|'
    match=re.search(pattern,expression)
    if not match:
        raise ValueError(f"Missing quoted proof for {row['selector']}")
    stop=expression.index(b'|'+match[1]+b'}',match.end())
    body=expression[match.end():stop]
    if 'standalone_prefix' in row:
        if b'Miz3_inline.prove_block' not in expression or not re.match(rb'(?:proof\n|by\s)',body):
            raise ValueError(f"Different source proof format for {row['selector']}")
        body=row['standalone_prefix'].encode()+body
    if sha256(body).hexdigest()!=row['proof_sha256']:
        raise ValueError(f"Different quoted proof for {row['selector']}")
    return body


TYPED_LOGIC = re.compile(rb'\((?:\((?:!|\?|@|==>|=|/\\|\\/)\)|COND|GSPEC|SETSPEC|NUMERAL)\s+:')
TYPED_ATOM = re.compile(rb'\([A-Za-z_][A-Za-z0-9_\x27%]* +:[^)\r\n;]{1,120}\)')
TYPING_HEADER = 'file\tselector\ttyped_logical_operators\trepeated_atom_annotations\tfirst_typed_operator_proof_line\n'


def typing_candidate(body, row):
    """Flag explicit operator spelling and heavily repeated type ascriptions for review."""
    operators = list(TYPED_LOGIC.finditer(body))
    repeated = sum(count - 1 for count in Counter(TYPED_ATOM.findall(body)).values())
    if len(operators) < 3 and repeated < 12:
        return None
    line = body.count(b'\n', 0, operators[0].start()) + 1 if operators else ''
    return row['file'], row['selector'], len(operators), repeated, line


def typing_report(candidates):
    ordered = sorted(candidates, key=lambda row: (-row[2], -row[3], row[0], row[1]))
    return TYPING_HEADER + ''.join('\t'.join(map(str, row)) + '\n' for row in ordered)


def collect_typing_stats(read, groups, files):
    stats = TypingStats()
    for file in files:
        stats.by_file[file]
        if rows := groups.get(file):
            source = read(file)
            for row in rows:
                stats.add(row, proof_text(source, row))
    return stats


def presentation_inventory(source, rows, typing_candidates, typing_stats):
    """Count observable features in the exact proof bodies chosen for this file."""
    branch_bodies=context_bodies=branch_calls=0
    lengths=[]
    for row in rows:
        body=proof_text(source,row)
        typing_stats.add(row,body)
        branches=body.count(b'MIZ3_HOL_BRANCHES')
        branch_bodies+=bool(branches)
        branch_calls+=branches
        context_bodies+=b'MIZ3_HOL_CONTEXT' in body
        lengths.append(len(body))
        if candidate := typing_candidate(body, row):
            typing_candidates.append(candidate)
    ordered=sorted(lengths)
    return [len(rows),branch_bodies,context_bodies,branch_calls,ordered[(len(rows)-1)//2],ordered[-1]]


def original_file_coverage(file, original, replacements, whole_file, scan, calls):
    """Measure pinned source bytes, counting a shared or nested replacement range once."""
    ranges=sorted({tuple(row['original']) for row in replacements})
    covered_bytes=end=0
    for start,stop in ranges:
        if not 0<=start<stop<=len(original):
            raise ValueError(f'Original replacement outside {file}: {start}, {stop}')
        covered_bytes+=max(0,stop-max(start,end))
        end=max(end,stop)
    parsed=scan=='parsed'
    covered_calls=sum(row[4] in ('checked call','within a checked replacement') for row in calls)
    return [file,len(original),covered_bytes,len(replacements),int(bool(whole_file)),scan,
            len(calls) if parsed else '',covered_calls if parsed else '',
            int(covered_calls==len(calls)) if parsed and calls else '',sha256(original).hexdigest()]


def release(root,tree,output,checks,corpus=None,proof_calls=None,typing_history=(),provenance_history=(),
            *, importer_snapshot=None):
    pin=subprocess.check_output(['git','-C',root,'rev-parse','HEAD'],text=True).strip()
    tracked={p.decode() for p in subprocess.check_output(['git','-C',root,'ls-tree','-r','--name-only','-z',pin]).split(b'\0') if p}
    scan,sites = read_scan(proof_calls,pin) if proof_calls else ({},{})
    site_files,site_rows = [],[]
    if proof_calls and set(scan)!={f for f in tracked if f.endswith(('.ml','.hl'))}:
        raise ValueError('Proof site scan must account for every tracked ML source')
    reference=tree/'miz3-reference'
    rows=[json.loads(line) for line in (reference/'correspondence.jsonl').read_text().splitlines()]
    files=defaultdict(list)
    for row in rows: files[row['file']].append(row)
    checks_by_file=defaultdict(list)
    receipts={}
    failed_runs=[]
    file_returns=[]
    window_returns=[]
    window_selectors=defaultdict(set)

    def retain_receipt(path, spec, lines):
        if path.name in receipts and receipts[path.name][2] != path:
            raise ValueError(f'Source receipt name {path.name!r} used by {receipts[path.name][2]} and {path}')
        receipts[path.name]=(spec,lines,path)

    for path in checks:
        # A check directory identifies the exact tree it loaded. Only transfer
        # a whole-file result when all selected proof bindings and bytes match.
        spec=json.loads((path/'verification.json').read_text())
        complete=(path/'verified.ok').exists()
        returned=returned_source_files(path,spec['files'])
        if window := spec.get('source_window'):
            file=window['file']
            if not complete or file not in returned or file not in files:
                continue
            if spec['source_commit'] != pin or file not in tracked:
                raise ValueError(f'Original source window receipt differs in {path}')
            lines=(path/'embedded.tsv').read_text().splitlines()
            checked=dict(line.split('\t',1) for line in lines)
            original=subprocess.check_output(['git','-C',root,'show',pin+':'+file])
            chosen=checked_window_selectors(spec,original,(tree/file).read_bytes(),files[file],checked)
            window_selectors[file].update(chosen)
            window_returns.append(dict(**window,run=path.name))
            retain_receipt(path,spec,lines)
            continue
        if not complete:
            reports=[path/name for name in ('verify.log','inline.log','verified.log')]
            logs=[candidate for log in reports for candidate in (log,log.with_suffix('.log.gz')) if candidate.is_file()]
            tail=b''
            if logs:
                log=logs[0]
                opener=gzip.open if log.suffix=='.gz' else open
                with opener(log,'rb') as transcript:
                    transcript.seek(max(0,transcript.seek(0,2)-12000))
                    tail=transcript.read()
            tail=tail.decode(errors='replace')
            if 'Error in included file' in tail:
                errors=re.findall(r'^Embedded Miz3 proof failed at (.+)$',tail,re.M)
                for f,digest in spec['files'].items():
                    if f not in returned and f in files and sha256((tree/f).read_bytes()).hexdigest()==digest:
                        failed_runs.append((f,path.name,'|'.join(spec['loads']),errors[-1] if errors else ''))
            if not returned:continue
        with (path/'embedded.tsv').open() as report:
            run=[line.rstrip('\n') for line in report if line.endswith('\tchecked\n')]
        done={r.split('\t',1)[0] for r in run if r.endswith('\tchecked')}
        relevant=False
        for f,digest in spec['files'].items():
            if not complete and f not in returned:continue
            if f in files and sha256((tree/f).read_bytes()).hexdigest()==digest and all(r['selector'] in done for r in files[f]):
                checks_by_file[f].append(path.name)
                if f in returned:
                    driver_complete=complete and 'interrupted_driver' not in spec
                    file_returns.append((f,path.name,'|'.join(spec['loads']),digest,'completed' if driver_complete else 'file returned before driver completion'))
                relevant=True
        if relevant:
            retain_receipt(path,spec,run)
    for file, chosen in window_selectors.items():
        if not checks_by_file[file] and chosen != {row['selector'] for row in files[file]}:
            raise ValueError(f'Rewritten source windows omit checked proofs in {file}')
    bootstrap=reference/'bootstrap.zip'
    inventory=[]
    coverage_rows=[]
    presentation_rows=[]
    typing_candidates=[]
    typing_stats=TypingStats()
    runtime = importer_snapshot if importer_snapshot is not None else root / 'miz3'
    helpers = {'miz3/' + n: runtime / n for n in RUNTIME}
    tmp=output.with_suffix('.partial')
    with ZipFile(bootstrap,'w',ZIP_DEFLATED) as boot,ZipFile(tmp,'w',ZIP_DEFLATED,compresslevel=5) as z:
        def add(name,data,mode=stat.S_IFREG|0o644):
            entry=ZipInfo('hol-light/'+name);entry.external_attr=mode<<16;entry.create_system=3
            z.writestr(entry,data,compress_type=ZIP_DEFLATED,compresslevel=5)
        presentations=Counter(row.get('presentation','other checked export') for row in rows)
        add('miz3-reference/proof-presentations.tsv',
            ('presentation\tbindings\n'+''.join(f'{name}\t{count}\n' for name,count in
             sorted(presentations.items()))).encode())
        proc=subprocess.Popen(['git','-C',root,'archive','--format=tar',pin],stdout=subprocess.PIPE)
        with tarfile.open(fileobj=proc.stdout,mode='r|') as snapshot:
            for f in snapshot:
                name=f.name
                if f.isdir():continue
                if f.issym():
                    add(name,f.linkname.encode(),stat.S_IFLNK|0o777);continue
                if not f.isfile():raise ValueError(('unexpected archive member',name))
                original=snapshot.extractfile(f).read();data=original
                if name in files:
                    data=(tree/name).read_bytes();audit_preservation(original,data,files[name])
                    presentation_rows.append([name,*presentation_inventory(data,files[name],typing_candidates,typing_stats)])
                if name in helpers:
                    if name in files:raise ValueError(('runtime implementation also selected for conversion',name))
                    data=helpers.pop(name).read_bytes()
                if (name in files and '/' not in name) or name=='Examples/holby.ml':
                    boot.writestr(name,original)
                if name.endswith(('.ml','.hl')):
                    typing_stats.by_file[name]
                    inventory.append([name,len(files.get(name,[])),','.join(checks_by_file[name]),sha256(original).hexdigest(),sha256(data).hexdigest()])
                parser_status,calls='unscanned',[]
                if name in scan:
                    result,calls=compare_sites(name,original,data,scan[name],sites.get(name,[]),files.get(name,[]))
                    site_files.append(result)
                    site_rows.extend(calls)
                    parser_status=result[2]
                if name.endswith(('.ml','.hl')):
                    coverage_rows.append(original_file_coverage(name,original,files.get(name,[]),
                                         checks_by_file[name],parser_status,calls))
                add(name,data,stat.S_IFREG|f.mode)
        if proc.wait()!=0:raise RuntimeError('git archive failed')
        boot.close()
        buffer=StringIO(newline='')
        writer=csv.writer(buffer)
        writer.writerow(['original_file','original_bytes','bytes_in_replaced_original_ranges',
                         'independently_checked_positions','whole_rewritten_file_checked',
                         'literal_call_scan','literal_calls_found','literal_calls_covered',
                         'all_detected_literal_calls_covered','original_sha256'])
        writer.writerows(sorted(coverage_rows))
        add('miz3-reference/original-file-coverage.csv',buffer.getvalue().encode())
        table=['file\tproofs\twith_branch_helper\twith_context_helper\tbranch_helper_occurrences\tmedian_bytes_lower\tmax_bytes']
        table.extend('\t'.join(map(str,row)) for row in sorted(presentation_rows))
        add('miz3-reference/proof-presentation-by-source.tsv', ('\n'.join(table)+'\n').encode())
        add('miz3-reference/proof-typing-candidates.tsv', typing_report(typing_candidates).encode())
        for kind,name in REPORTS.items():
            add('miz3-reference/'+name,typing_stats.report(kind).encode())
        add('miz3-reference/'+HISTORY_MEMBER,typing_stats.history(*typing_history).encode())
        for name,path in helpers.items():add(name,path.read_bytes())
        for path in reference.rglob('*'):
            if path.is_file() and path.name not in (*REPORTS.values(),HISTORY_MEMBER,PROVENANCE_FILES,
                                                   PROVENANCE_PROOFS,PROVENANCE_HISTORY,PROVENANCE_METHOD):
                add(str(path.relative_to(tree)),path.read_bytes())
        if corpus is not None:
            with ZipFile(corpus) as native:
                selectors={line.split('\t',1)[0] for line in native.read('proof-index.tsv').decode().splitlines()[1:]}
                unplaced={line.split('\t',1)[0] for line in (reference/'unplaced.tsv').read_text().splitlines()}
                if json.loads(native.read('summary.json'))['commit']!=pin or selectors!={r['selector'] for r in rows}|unplaced:
                    raise ValueError('Native corpus and source snapshot have different revisions or proof inventories')
                if 'source-proofs.tsv' in native.NameToInfo:
                    provenance = ProofProvenance(native, [row[0] for row in coverage_rows], archive_matches=True)
                    if {row['selector'] for row in rows} != {row[1] for row in provenance.proofs}:
                        raise ValueError('Proof provenance and source positions differ')
                    for report in (PROVENANCE_PROOFS, PROVENANCE_FILES):
                        add('miz3-reference/'+report,provenance.report(report).encode())
                    add('miz3-reference/'+PROVENANCE_HISTORY,provenance.history(*provenance_history).encode())
                    add('miz3-reference/'+PROVENANCE_METHOD,ARCHIVE_MATCH_METHOD)
                for ledger in ('profiles.tsv','source-coverage.tsv','explicit-timing-retries.tsv','outstanding-bindings.tsv','outstanding-profile-sequents.tsv','syntax-scan-issues.tsv'):
                    add('miz3-reference/'+ledger,native.read(ledger))
                for ledger in ('source-proofs.tsv','declaration-sequents.tsv','upstream-miz3.tsv','local-proofs.tsv','stock-comparisons.tsv','proof-generators.tsv','profile-evidence.tsv','source-exceptions.tsv','checker-implementation-bindings.tsv'):
                    if ledger in native.NameToInfo:
                        add('miz3-reference/'+ledger,native.read(ledger))
                if 'source-editions.tsv' in native.NameToInfo:
                    records=native.read('source-editions.tsv').decode().splitlines()[1:]
                    rows_out=['file\tcompanion\tnative_proofs\tdeclarations\tnormalized_sha256\tnormalized_file\tbinding_receipts']
                    for line in records:
                        file,companion,proofs,decls,digest,source_member,receipt_member=line.split('\t')
                        artifact='miz3-reference/source-editions/'+file
                        add(artifact,native.read(source_member))
                        add(artifact+'.tsv',native.read(receipt_member))
                        rows_out.append('\t'.join([file,companion,proofs,decls,digest,artifact,artifact+'.tsv']))
                    add('miz3-reference/source-editions.tsv','\n'.join(rows_out)+'\n')
                if 'prefix-positions.tsv' in native.NameToInfo:
                    header,*records=native.read('prefix-positions.tsv').decode().splitlines()
                    exact=[]
                    for record in records:
                        _,file,digest,_=record.split('\t')
                        if file in files and sha256((tree/file).read_bytes()).hexdigest()==digest:exact.append(record)
                    add('miz3-reference/prefix-positions.tsv','\n'.join([header,*exact])+'\n')
        if proof_calls:
            tables=[('proof-site-files.tsv','file\toriginal_sha256\tparser_status\tliteral_calls\tdiagnostic\tparser',site_files),
                    ('proof-sites.tsv','file\toriginal_start\toriginal_end\tenclosing_bindings\tplacement\tselectors\toriginal_call_sha256',site_rows)]
            for name,header,body in tables:
                add('miz3-reference/'+name,header+'\n'+''.join('\t'.join(row)+'\n' for row in body))
        add('miz3-reference/sources.tsv','file\tembedded\tcomplete_inline_runs\toriginal_sha256\treleased_sha256\n'+''.join('\t'.join(map(str,x))+'\n' for x in inventory))
        if file_returns:
            add('miz3-reference/returned-files.tsv','file\trun\tload_files\treleased_sha256\trun_status\n'+''.join('\t'.join(r)+'\n' for r in sorted(file_returns)))
        if window_returns:
            ordered_windows=sorted(window_returns,key=lambda row:(row['file'],row['original_range'],row['run']))
            add('miz3-reference/source-window-checks.jsonl',''.join(json.dumps(row,sort_keys=True)+'\n' for row in ordered_windows))
        add('miz3-reference/source-load-failures.tsv','file\trun\tload_files\tfailing_selector_if_reported\n'+''.join('\t'.join(row)+'\n' for row in sorted(failed_runs)))
        for name,(spec,lines,folder) in receipts.items():
            add('miz3-reference/checks/'+name+'.json',json.dumps(spec,indent=2))
            stamp=folder/'runtime.tsv'
            if stamp.is_file():add('miz3-reference/checks/'+name+'-runtime.tsv',stamp.read_bytes())
            add('miz3-reference/checks/'+name+'.tsv',''.join(l+'\n' for l in lines))
        nverified=sum(len(files[f]) for f,x in checks_by_file.items() if x)
        examples={row['selector'].rsplit(':',2)[-2]:row['file'] for row in rows
                  if row.get('presentation')=='readable-structured'}
        example_text=', '.join(f'`{name}` in `{examples[name]}`' for name in
                              ('ADD_SYM','LT_ADD2','REAL_INV_INV','DIVIDES_PRIME_BINOM') if name in examples)
        methods=(f"The exporter selected {presentations['readable-structured']:,} general structured proofs, "
                 f"{presentations['readable-direct']:,} direct justifications and "
                 f"{presentations['readable-list-induction']:,} list-induction presentations. "
                 f"{presentations['upstream-miz3']:,} bodies came from upstream Miz3. "
                 f"The remaining {presentations['other checked export']:,} use other checked renderings.")
        if example_text:
            methods+=' Examples of the general exporter include '+example_text+'.'
        guide=f"""# HOL Light with embedded Miz3 proofs

This release includes all {len(tracked):,} tracked files from HOL Light commit `{pin}`. It contains {len(rows):,} independently checked Miz3 proofs in {len(files):,} original source files. The audit compared every byte outside the replaced expressions with the pinned Git sources. The checker and importer changes are under `miz3/`. The rest of the tracked tree comes from the same Git archive.

{methods} The table in `miz3-reference/proof-presentations.tsv` records the method counts for this edition. The per-file table in `miz3-reference/proof-presentation-by-source.tsv` counts proofs that still contain the branch or context replay helper and gives their median and maximum body sizes across the file. The `proof-typing-by-proof.tsv` and `proof-typing-by-file.tsv` tables count explicitly typed atom occurrences. The `proof-typing-symbols*.tsv` tables give frequencies by symbol. `proof-typing-history.tsv` tracks file totals across snapshots identified by the digest of their proof inventory. These tables count parenthesized atom ascriptions in the saved proof text, including its statement. `proof-typing-candidates.tsv` also flags patterns for manual review.

In a direct proof the original HOL statement quotation remains, followed by its declarative proof between OCaml quoted-string delimiters. `Miz3_inline.prove` checks the text, compares its result with the original statement, and returns the checked theorem. Matching permits a bijective renaming of automatically invented type variables across parser runs. Original free term parameters and explicitly named types must agree. Grouped theorem bindings retain their OCaml tuple or list shape. Checked top-level theorem expressions without a name stay in their original positions as expressions. Their location-based names appear only in proof provenance.

## Run a rewritten development

Build this checkout with the usual HOL Light OCaml 4.14 environment and `make`. From its root run

```sh
python3 miz3/verify_miz3_sources.py --load Library/card.ml --expect Library/card.ml --expect Library/wo.ml --out /tmp/inline-card
```

You can instead supply `--host /path/to/built-stock-hol-light` at the pinned revision. The loader starts the original HOL core, builds Miz3, then executes the rewritten development in source order. The stock core files required for this bootstrap are in `miz3-reference/bootstrap.zip`. The converted foundational files are included for source comparison and independent proof checking. Booting the checker itself from those translated foundations is a separate task.

For a new load, use its upstream entry file with `--load`. Use `--expect` for each changed source whose full set of embedded bindings must be reached. The command checks the exact stored original sequent of every embedded proof that runs. Its `embedded.tsv` is the run receipt. Each verification needs a fresh output directory.

## Coverage in this archive

The original-file table in `miz3-reference/original-file-coverage.csv` reports the pinned byte size of each ML or HL file, the union of its replaced original byte ranges, and how many checked proofs occupy those ranges. A replacement can retain the original HOL statement quotation. A whole-file check verifies each embedded body reached while loading that particular rewritten file.

Every embedded proof passed the standalone text checker. Complete in-place source-load receipts in this snapshot cover {nverified:,} of those proof bindings. `miz3-reference/sources.tsv` lists each tracked HOL/OCaml source, original and released hashes, embedded count, and any complete in-place checks. `miz3-reference/correspondence.jsonl` maps original byte ranges to replacements by binding. `miz3-reference/repeated-source-visits.tsv` maps later checked visits to the original proof position. `miz3-reference/unplaced.tsv` gives the reason for each checked selector without a separate replacement. `miz3-reference/source-load-failures.tsv` identifies failed source verification runs on the same file bytes, including the failing proof when the checker reported it. The repository has additional developments and original tactic proofs. Their presence in the source tree does not count as a Miz3 conversion.

Justifications can use external programs also required by the original development. For `Examples/prover9.ml` both `prover9` and `prooftrans` must be on PATH. The native run used the LADR 2009-11A distribution. For `Mizarlight/make.ml`, first compile the syntax extension with `make -C Mizarlight` from the built checkout. For a binding using `(UNDISCH o prove)`, the embedded Miz3 text proves the implication. The source evaluator applies the recorded HOL inference and checks the resulting hypothesis and conclusion.

See `miz3/HOL_IMPORT.md` for proof generation and corpus checking.
"""
        if corpus is not None:
            guide+='\nThe full file inventory is in `miz3-reference/source-coverage.tsv`. Each row gives the proof counts, observed declarations, outstanding bindings, and available load evidence. The run paths refer to the matching native corpus ZIP. `miz3-reference/profiles.tsv` lists upstream entry points and their status. `miz3-reference/outstanding-profile-sequents.tsv` identifies exact original sequents still awaiting a successful check.\n'
        if window_returns:
            guide+=(f"\nFresh-session checks cover {sum(map(len,window_selectors.values())):,} embedded proofs. "
                    "`miz3-reference/source-window-checks.jsonl` records the original byte ranges, "
                    "their verified rewritten hashes and the check receipts. Use `--source-window START STOP` "
                    "with the original ordered loads from the corresponding verification receipt to repeat a check.\n")
        if proof_calls:
            counts=Counter(r[4] for r in site_rows)
            guide+=f"\nThe source parser located {len(site_rows):,} literal calls to `prove` or `time prove`, including local lemmas. Of these, {counts['checked call']:,} have directly checked Miz3 bodies, {counts['within a checked replacement']:,} lie inside a checked replacement and {counts['original call retained']:,} remain in original code. {counts['overlaps a checked replacement']:,} intersect a replacement boundary. A call inside a replaced outer expression has no separate proof count. The byte ranges, original call hashes, enclosing bindings and replacement selectors are in `miz3-reference/proof-sites.tsv`. File-specific parse results and diagnostics are in `miz3-reference/proof-site-files.tsv`. Higher-order calls and other proof constructors are outside this syntax scan.\n"
        z.writestr('README.md',guide)
    with ZipFile(tmp) as z:
        if z.testzip() is not None:raise ValueError('release failed its ZIP integrity check')
        if len(set(z.namelist()))!=len(z.namelist()):raise ValueError('duplicate release path')
        missing=tracked-{n.removeprefix('hol-light/') for n in z.namelist() if n.startswith('hol-light/')}
        if missing:raise ValueError(f'Tracked files missing from release: {sorted(missing)}')
    tmp.replace(output)
    print(f'{len(rows)} embedded, {len(files)} changed source files, {nverified} checked in place; {output.stat().st_size} bytes')


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--root',type=Path,default=Path(__file__).resolve().parents[1]);p.add_argument('--tree',type=Path,required=True)
    p.add_argument('--out',type=Path,required=True)
    p.add_argument('--check',type=Path,action='append',default=[])
    p.add_argument('--corpus',type=Path,help='matching native proof archive to include its development ledgers')
    p.add_argument('--proof-calls',type=Path,help='pinned scan of literal prove calls in all ML sources')
    a=p.parse_args();release(a.root.resolve(),a.tree.resolve(),a.out.resolve(),a.check,a.corpus,a.proof_calls)

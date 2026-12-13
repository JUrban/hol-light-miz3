#!/usr/bin/env python3
"""Join the archived checks and remaining evidence by pinned original source file."""
import argparse
from collections import defaultdict
import csv
from functools import cache
import gzip
from hashlib import md5, sha256
from io import BytesIO
import json
from pathlib import Path
import re
from zipfile import ZipFile

from index_outstanding import cases, corpus_binding_flags, table


REFERENCE = 'hol-light/miz3-reference/'
BOOTSTRAP_ROLES = {
    'bignum_num.ml': ('Num implementation of bignum support', (b'include Num;;', b'num_of_big_int')),
    'bignum_zarith.ml': ('Zarith implementation of bignum support', (b'module Num = struct', b'type num = Q.t')),
    'hol.ml': ('HOL Light toplevel bootstrap', (b'include Hol_loader;;', b'else loads "hol_lib.ml";;')),
    'hol_loader.ml': ('HOL Light source loader', (b'let loads s = load_on_path', b'let needs s =')),
    'inline_load.ml': ('HOL Light OCaml build utility', (b'inline_load.ml <input.ml> <output.ml>',
                                                        b'let fout = open_out (Sys.argv.(2));;')),
}


def selector_file(selector):
    return selector.removeprefix('@binding:').rsplit(':', 4)[0]


def group(rows, key):
    entries = defaultdict(list)
    for row in rows:
        entries[key(row)].append(row)
    return entries


def optional(archive, member):
    return table(archive, member) if member in archive.NameToInfo else ()


def call_binding_positions(spans, supplements=()):
    positions = defaultdict(set)
    enclosing = defaultdict(set)
    forwarded = set()
    for path in (spans, *supplements):
        if path is None:
            continue
        for line in path.read_text().splitlines():
            fields = line.split('\t')
            if fields[:2] == ['!', 'forwarded']:
                _, _, outer_start, outer_end, file, line, column, name, start, end, *_ = fields
                outer_start, outer_end, start, end = map(int, (outer_start, outer_end, start, end))
                if not 0 <= outer_start <= start < end <= outer_end:
                    raise ValueError(f'Forwarded initializer outside its enclosing binding in {file}')
                forwarded.add((file, outer_start, outer_end, start, end, (int(line), int(column), name)))
                continue
            if len(fields) != 9 or fields[0] == '!':
                continue
            file, line, column, name, start, end, *_ = fields
            start, end = int(start), int(end)
            position = int(line), int(column), name
            positions[file, start, end].add(position)
            enclosing[file, name].add((start, end, *position))
    # A returned tuple may forward a theorem directly from a local initializer.
    # Keep the original tuple's span for enclosure and link the initializer's
    # exact call to the returned theorem's observed binding.
    for file, outer_start, outer_end, start, end, position in forwarded:
        if (outer_start, outer_end, *position) not in enclosing.get((file, position[2]), ()):
            raise ValueError(f'Missing outer span for forwarded initializer in {file}')
        positions[file, start, end].add(position)
    return positions, enclosing


def selector_positions(selectors):
    return group(sorted(set(selectors)), lambda selector: selector.rsplit(':', 1)[0])


def archived_profile_attempt(archive, prefix):
    def present(names):
        return [prefix + name for name in names if prefix + name in archive.NameToInfo]

    status = present(('status.txt',))
    specification = present(('profile.json',))
    profile = json.loads(archive.read(specification[0])) if specification else {}
    result = dict(run=prefix, status=archive.read(status[0]).decode().strip() if status else None,
                roots=profile.get('roots'), shared_first_need=profile.get('shared_first_need'),
                shared_needs_in_order=profile.get('shared_needs_in_order'),
                load_evidence=present(('profile.json', 'run.json', 'loaded.tsv', 'load-trace.tsv',
                                       'shared-first-need.tsv', 'source-prefixes.json', 'source-compatibility.json',
                                       'original-loaded.ok', 'independent-loaded.ok')),
                transcripts=present(('original.log', 'original.log.gz', 'independent.log', 'independent.log.gz',
                                     'original.exit.json', 'independent.exit.json', 'upstream-exceptions.tsv')))
    if windows := {file: receipt for file, receipt in profile.get('ordinary_source_prefixes', {}).items()
                   if 'original_window' in receipt}:
        result['original_source_windows'] = windows
    if context := profile.get('source_window_context'):
        result['original_source_window_context'] = context
    if unobserved := profile.get('unobserved_selected_positions'):
        result['unobserved_selected_positions'] = unobserved
    return result


def archived_original_source_failures(source, corpus, pin, coverage, stock):
    results = defaultdict(list)
    for member in sorted(corpus.NameToInfo):
        if not (member.startswith('runs/') and member.endswith('/original-source-failure.json')):
            continue
        prefix = member.removesuffix('original-source-failure.json')
        record = json.loads(corpus.read(member))
        file = record['file']
        profile = json.loads(corpus.read(prefix + 'profile.json'))
        missing = record.get('missing_original_dependency')
        preload = record.get('original_preload')
        window = record.get('original_source_window')
        route = [preload, file] if preload else [file]
        driver = 'stock hol.ml; ' + '; '.join('loadt ' + entry for entry in route)
        if window:
            start, end = window['original_range']
            driver += f' [{start}, {end})'
        if (profile.get('source_commit') != pin or profile.get('roots') != [file]
                or not profile.get('ordinary_reproduction')
                or record['original_source_sha256'] != coverage[file]['original_sha256']
                or profile.get('original_source_sha256') != record['original_source_sha256']
                or record['driver'] != driver):
            raise ValueError(f'Original source failure has an inconsistent loading context for {file}')
        if preload and (profile.get('original_preload') != preload
                        or record.get('original_preload_sha256') != coverage[preload]['original_sha256']):
            raise ValueError(f'Original source failure has a different prerequisite in {file}')
        if missing and any(entry == missing or entry.endswith('/' + missing) for entry in coverage):
            raise ValueError(f'The original source tree contains the reported missing prerequisite in {file}')
        line = record['line']
        transcripts = []
        for role in ('original', 'independent'):
            status = json.loads(corpus.read(f'{prefix}{role}.exit.json'))
            transcript = next(name for name in (f'{prefix}{role}.log', f'{prefix}{role}.log.gz')
                              if name in corpus.NameToInfo)
            data = corpus.read(transcript)
            if transcript.endswith('.gz'):
                data = gzip.decompress(data)
            location = rf'(?m)^File "[^"\n]*{re.escape(file)}", line {line},'.encode()
            lines = data.splitlines()
            if missing:
                location_matched = file.encode() in data and (role == 'independent'
                    or f'ORIGINAL_TRIG_TEST_NEEDS\t{missing}'.encode() in lines)
            else:
                location_matched = re.search(location, data)
            if (status['source_loaded'] or not location_matched
                    or record['description'].encode() not in lines):
                raise ValueError(f'Original {role} loader did not reproduce the archived failure in {file}')
            transcripts.append(transcript)
        original = (stock / file).read_bytes() if stock is not None else source.read('hol-light/' + file)
        if sha256(original).hexdigest() != record['original_source_sha256']:
            continue
        lines = original.splitlines(keepends=True)
        if not 1 <= line <= len(lines):
            raise ValueError(f'Original source failure is outside the pinned file {file}')
        if missing and lines[line - 1].strip() != f'needs "{missing}";;'.encode():
            raise ValueError(f'The missing dependency is outside the archived source location in {file}')
        first_unreached = sum(map(len, lines[:line]))
        replay = [f'loadt "{entry}";;' for entry in route]
        if window:
            staged = re.sub(rb'[^\r\n]', b' ', original[:start]) + original[start:end]
            phrase = window['failed_phrase_start']
            first_line = window['failed_phrase_first_line'].encode()
            error_start = sum(map(len, lines[:line-1]))
            boundaries = set()
            offset = 0
            for source_line in lines:
                boundaries.add(offset)
                offset += len(source_line)
            boundaries.add(offset)
            if (not {start, end, phrase} <= boundaries or
                    not 0 <= start <= phrase <= error_start < first_unreached <= end or
                    not original[phrase:].startswith(first_line + b'\n') or
                    not record['description'].startswith('Error: Unbound value ') or
                    sha256(staged).hexdigest() != window['sha256'] or
                    staged != corpus.read(prefix + window['archive_member']) or
                    profile.get('original_source_window') != window):
                raise ValueError(f'The archived original window does not reproduce the failing phrase in {file}')
            first_unreached = phrase
        results[file].append(dict(record, evidence=member, transcripts=transcripts,
                                  first_unreached_byte=first_unreached,
                                  reproduction_phrases=replay))
    for row in optional(corpus, 'source-exceptions.tsv'):
        transcript = row['run_log']
        prefix = transcript.rsplit('/', 1)[0] + '/'
        receipt = prefix + 'interactive-test-check.json'
        if receipt not in corpus.NameToInfo:
            continue
        file, line = row['file'], int(row['line'])
        metadata = json.loads(corpus.read(receipt))
        profile = json.loads(corpus.read(prefix + 'profile.json'))
        status = json.loads(corpus.read(prefix + 'original.exit.json'))
        roots = profile['roots']
        source_digest = coverage[file]['original_sha256']
        if (metadata['original'] != file or metadata['original_sha256'] != source_digest
                or metadata['expected_countermodel_line'] != line or not metadata['returned']
                or not roots or roots[-1] != file or status['source_loaded']
                or row['original_checker_diagnostic'].encode() not in corpus.read(transcript)):
            raise ValueError(f'Original interactive test failure does not match the archived replay in {file}')
        original = (stock / file).read_bytes() if stock is not None else source.read('hol-light/' + file)
        if sha256(original).hexdigest() != source_digest:
            continue
        lines = original.splitlines(keepends=True)
        phrase = row['binding'].encode().strip().removesuffix(b';;').rstrip()
        if not 1 <= line <= len(lines) or lines[line - 1].strip().removesuffix(b';;').rstrip() != phrase:
            raise ValueError(f'Original interactive test stopped at a different phrase in {file}')
        results[file].append(dict(file=file, line=line, description=row['original_checker_diagnostic'],
                                  original_source_sha256=source_digest, evidence=receipt, transcripts=[transcript],
                                  first_unreached_byte=sum(map(len, lines[:line])),
                                  reproduction_phrases=[f'loadt "{entry}";;' for entry in roots]))
    return results


def unobserved_local_calls(source, corpus, coverage, retained_calls, prefixes, stock):
    results = defaultdict(list)

    @cache
    def original(file):
        if stock is not None:
            data = (stock / file).read_bytes()
        else:
            with ZipFile(BytesIO(source.read(REFERENCE + 'bootstrap.zip'))) as bootstrap:
                data = (bootstrap.read(file) if file in bootstrap.NameToInfo
                        else source.read('hol-light/' + file))
        return data if sha256(data).hexdigest() == coverage[file]['original_sha256'] else None

    sites = {(file, int(site['original_start'])): site
             for file, calls in retained_calls.items() for site in calls}
    for prefix in sorted(set(prefixes)):
        members = {name: prefix + name for name in ('profile.json', 'load-trace.tsv', 'original-loaded.ok')}
        if any(member not in corpus.NameToInfo for member in members.values()):
            continue
        profile = json.loads(corpus.read(members['profile.json']))
        if not (missing := profile.get('unobserved_local_sites')):
            continue
        selected = set(profile.get('selected_target_positions', ()))
        requested = {tuple(site) for site in profile.get('local_sites', ())}
        unobserved = set(profile.get('unobserved_selected_positions', ()))
        trace = dict(line.split('\t', 1) for line in corpus.read(members['load-trace.tsv']).decode().splitlines())
        for file, offset in missing:
            site = sites.get((file, offset))
            if site is None or (file, offset) not in requested or file not in trace:
                continue
            data = original(file)
            if data is None or trace[file] != md5(data).hexdigest():
                continue
            stop = int(site['original_end'])
            if sha256(data[offset:stop]).hexdigest() != site['original_call_sha256']:
                raise ValueError(f'Archived local attempt has the wrong source range at {file}:{offset}')
            line = data.count(b'\n', 0, offset) + 1
            column = offset - data.rfind(b'\n', 0, offset) - 1
            selector = f'@binding:{file}:{line}:{column}:__miz3_local_{offset}:0'
            if selector not in selected or selector not in unobserved:
                continue
            flags = corpus_binding_flags(profile, selector, trace)
            if profile.get('source_mode') == 'original hol_lib.ml bootstrap' and profile.get('roots') == [file]:
                flags = ['--core-file', file, '--entry-bindings-only', '--binding', selector,
                         '--local-site', f'{file}:{offset}']
            receipt = dict(run=prefix, selector=selector, observation='observer did not record the requested call',
                           profile=members['profile.json'], load_trace=members['load-trace.tsv'],
                           original_load_receipt=members['original-loaded.ok'])
            if flags:
                receipt['replay_flags'] = flags
            results[file, offset].append(receipt)
    return results


def parser_source_role(source, file, scan):
    if scan['parser_status'] != 'parse issue':
        return None
    if file.startswith('pa_j/pa_j_') or file == 'Mizarlight/pa_f.ml':
        role = 'OCaml grammar extension'
        markers = (b'open Pcaml;', b'\nEXTEND\n')
    elif file == 'RichterHilbertAxiomGeometry/thmFontHilbertAxiom.ml':
        role = 'Miz3 command and theorem template'
        markers = (b'ocaml\n', b'Theorem/Proof templates:\n', b'let  = theorem `;')
    else:
        return None
    return source_role(source, file, scan['original_sha256'], role, markers)


def source_role(source, file, digest, role, markers):
    member = 'hol-light/' + file
    contents = source.read(member)
    if sha256(contents).hexdigest() != digest:
        raise ValueError(f'Source role evidence must use the original bytes in {file}')
    witnesses = []
    for marker in markers:
        start = contents.index(marker)
        witnesses.append(dict(original_range=[start, start + len(marker)], text=marker.decode()))
    return dict(role=role, source_member=member, witnesses=witnesses)


def ordered_dependency_loader(source, file, coverage):
    member = 'hol-light/' + file
    original = source.read(member)
    checksum = sha256(original).hexdigest()
    if checksum != coverage[file]['original_sha256']:
        raise ValueError(f'Ordered dependency loader has different original bytes in {file}')
    phrases = re.sub(rb'\(\*.*?\*\)', lambda match: b' ' * len(match.group()), original, flags=re.S)
    directive = re.compile(rb'(loadt\s+"([^"\n]+)")\s*;;')
    if directive.sub(b'', phrases).strip():
        raise ValueError(f'Unsupported phrase in the ordered dependency loader {file}')
    loads = []
    for match in directive.finditer(phrases):
        target = match[2].decode()
        original_range = list(match.span(1))
        if target not in coverage or original[slice(*original_range)] != match[1]:
            raise ValueError(f'Unverified load in {file} at {original_range[0]}')
        loads.append(dict(file=target, original_range=original_range, directive=match[1].decode(),
                          rewritten_file_returned=bool(int(coverage[target]['whole_rewritten_file_checked']))))
    if not loads:
        raise ValueError(f'Ordered dependency loader had no load commands in {file}')
    return dict(role='ordered dependency loader', source_member=member, original_sha256=checksum, loads=loads)


def bootstrap_references(source, coverage):
    references = defaultdict(list)
    directive = re.compile(rb'(?m)^[ \t]*(?:(?:then|else)[ \t]+)?(loads "([^"\n]+)")')
    for driver in ('hol.ml', 'hol_lib.ml'):
        member = 'hol-light/' + driver
        data = source.read(member)
        digest = sha256(data).hexdigest()
        if digest != coverage[driver]['original_sha256']:
            raise ValueError(f'Bootstrap loader evidence must use the original bytes in {driver}')
        for match in directive.finditer(data):
            file = match[2].decode()
            if file in coverage:
                references[file].append(dict(loader=driver, source_member=member, loader_sha256=digest,
                                             original_loader_range=list(match.span(1)), directive=match[1].decode()))
    return references


def archived_generator(source, corpus, member, pin, coverage, retained_calls, state):
    record = json.loads(source.read(member))
    file = record['file']
    start, end = record['original_range']
    digest = sha256(record['literal_call'].encode()).hexdigest()
    if (record['source_commit'] != pin or record['original_sha256'] != coverage[file]['original_sha256']
            or not any(int(site['original_start']) == start and int(site['original_end']) == end
                       and site['enclosing_bindings'] == record['enclosing_binding']
                       and site.get('original_call_sha256') == digest for site in retained_calls[file])):
        raise ValueError(f'Archived generator does not match the retained proof call in {file}')
    def check_transcript(data):
        transcript = gzip.decompress(data) if data.startswith(b'\x1f\x8b') else data
        lines = transcript.splitlines()
        number = record['transcript_line']
        signature = record['ordinary_signature'].encode().splitlines()
        if (sha256(transcript).hexdigest() != record['transcript_sha256'] or not signature or number < 1
                or lines[number - 1:number - 1 + len(signature)] != signature):
            raise ValueError(f'Original generator signature differs in {file}')

    check_transcript(corpus.read(record['corpus_transcript']))
    slice_profile = None
    if source_slice := record.get('original_source_slice'):
        run = record['corpus_transcript'].rsplit('/', 1)[0] + '/'
        if source_slice['profile_member'] != run + 'profile.json' or run + 'original-loaded.ok' not in corpus.NameToInfo:
            raise ValueError(f'The original source slice has no completed load in {file}')
        slice_profile = corpus.read(source_slice['profile_member'])
        profile = json.loads(slice_profile)
        ordinary = profile['ordinary_source_prefixes'][file]
        first, last = source_slice['original_range']
        if (profile['roots'] != [file] or not 0 <= first <= start < end <= last <= int(coverage[file]['original_bytes'])
                or ordinary.get('original_window', [0, ordinary['bytes']]) != [first, last]
                or ordinary['bytes'] != last or ordinary['prefix_sha256'] != source_slice['sha256']
                or ordinary['original_sha256'] != record['original_sha256']):
            raise ValueError(f'The archived original source slice differs in {file}')
        if load_context := profile.get('source_window_context'):
            if load_context['sha256'] != coverage[load_context['file']]['original_sha256']:
                raise ValueError(f'The source slice has a different original loader context in {file}')
    if binding := record.get('typed_binding_range'):
        first, last = binding
        signature = record['ordinary_signature'].split('\t')
        type_spelling = signature[5] if len(signature) == 6 else ''
        proves_a_theorem = type_spelling.endswith(' -> thm')
        produces_a_tactic = record.get('compiler_role') == 'tactic' and type_spelling == 'tactic'
        if (not 0 <= first <= start < end <= last <= int(coverage[file]['original_bytes'])
                or len(signature) != 6 or signature[:2] != ['MIZ3_GENERATOR_TYPE', file]
                or signature[3:5] != [str(first), str(last)]
                or not (proves_a_theorem or produces_a_tactic)):
            raise ValueError(f'Compiler evidence does not describe the retained generator in {file}')
        probe = corpus.read(record['reproduction_source'])
        if sha256(probe).hexdigest() != record['reproduction_source_sha256']:
            raise ValueError(f'Compiler source probe differs in {file}')
    if repaired := record.get('repaired_original_source'):
        run = record['corpus_transcript'].rsplit('/', 1)[0] + '/'
        compatibility = json.loads(corpus.read(run + 'source-compatibility.json'))
        if (repaired != run + 'source-compatibility.json' or compatibility['source_commit'] != pin
                or compatibility['pinned_source_sha256'] != record['original_sha256']
                or not compatibility['checked_boundary'] or not compatibility['source_returned']
                or compatibility['raised'] or run + 'original-loaded.ok' not in corpus.NameToInfo):
            raise ValueError(f'Archived repaired source did not return in {file}')
        prefix_data = corpus.read(run + 'driver-prefix.ml')
        staged = corpus.read(run + 'native-replay-source.ml')
        _, replaced_end = compatibility['replacement_range']
        suffix_size = int(coverage[file]['original_bytes']) - replaced_end
        if not 0 < suffix_size <= len(staged) or not replaced_end <= start < end:
            raise ValueError(f'Retained generator is outside the preserved suffix in {file}')
        suffix = staged[-suffix_size:]
        if (sha256(prefix_data).hexdigest() != compatibility['original_prefix_sha256']
                or sha256(staged).hexdigest() != compatibility['staged_loader_sha256']
                or sha256(suffix).hexdigest() != compatibility['original_suffix_sha256']
                or suffix[start - replaced_end:end - replaced_end] != record['literal_call'].encode()):
            raise ValueError(f'Retained generator differs in the repaired source replay in {file}')
    context = record.get('original_driver_prefix')
    prefix = None
    if context:
        driver = context['driver']
        original_loader = source.read('hol-light/' + driver)
        prefix = corpus.read(context['corpus_member'])
        next_loads = tuple(f'{loader} "{file}";;'.encode() for loader in ('needs', 'loads', 'loadt'))
        if (sha256(original_loader).hexdigest() != coverage[driver]['original_sha256'] or
                len(prefix) != context['bytes'] or sha256(prefix).hexdigest() != context['sha256'] or
                not original_loader.startswith(prefix) or
                not original_loader[len(prefix):].lstrip().startswith(next_loads)):
            raise ValueError(f'Original generator loading context differs in {file}')
    dependency = record.get('original_checker')
    checker = None
    if dependency:
        checker = corpus.read(dependency['corpus_member'])
        if (dependency['source_commit'] != pin or
                sha256(checker).hexdigest() != dependency['sha256'] or
                dependency['sha256'] != coverage[dependency['file']]['original_sha256']):
            raise ValueError(f'Original generator checker differs in {file}')
    if state is not None:
        archive = state / record['archive']
        if archive.is_file():
            if sha256(archive.read_bytes()).hexdigest() != record['archive_sha256']:
                raise ValueError(f'Original generator archive digest differs in {file}')
            with ZipFile(archive) as original:
                check_transcript(original.read(record['transcript_member']))
                if slice_profile is not None and (original.read('profile.json') != slice_profile
                                                  or original.read('original-loaded.ok') != b''):
                    raise ValueError(f'The restored archive has a different source slice in {file}')
                if context and original.read(context['archive_member']) != prefix:
                    raise ValueError(f'Original generator archive has a different loader prefix in {file}')
                if dependency and original.read(dependency['archive_member']) != checker:
                    raise ValueError(f'Original generator archive has a different checker in {file}')
            record['checkpoint_evidence'] = 'verified'
        else:
            record['checkpoint_evidence'] = 'archive_missing'
    return record


def archived_computed_examples(source, corpus, pin, coverage, stock):
    examples = defaultdict(list)
    profiles = ('runs/formal-original-computed-examples/', 'runs/formal-original-float-data-with-logging/')
    for member in sorted(corpus.NameToInfo):
        if not member.startswith(profiles) or not member.endswith('/profile.json'):
            continue
        root = member.removesuffix('profile.json')
        report = json.loads(corpus.read(member))
        file, = report['roots']
        driver = report['driver']
        if (report['source_commit'] != pin or report['profile'] != 'source/' + file or
                report['original_source_sha256'] != coverage[file]['original_sha256']):
            raise ValueError(f'Computed example has different original source metadata in {file}')
        original = (stock / file).read_bytes() if stock is not None else source.read('hol-light/' + file)
        if sha256(original).hexdigest() != report['original_source_sha256']:
            raise ValueError(f'Computed example has different original source bytes in {file}')
        loader = (stock / driver).read_bytes() if stock is not None else source.read('hol-light/' + driver)
        first, stop = report['driver_prefix_range']
        prefix = corpus.read(root + 'original-verifier-driver-prefix.ml')
        if (sha256(loader).hexdigest() != coverage[driver]['original_sha256'] or first != 0 or
                not loader[stop:].startswith(b'loadt "Formal_ineqs/verifier/m_verifier_main.hl";;') or
                prefix != loader[:stop] or sha256(prefix).hexdigest() != report['driver_prefix_sha256']):
            raise ValueError(f'Computed example has different original driver context in {file}')
        transcript = corpus.read(root + 'original.log').splitlines()
        returned = root + 'original-loaded.ok' in corpus.NameToInfo
        if returned != report['source_returned']:
            raise ValueError(f'Computed example has an inconsistent source return in {file}')
        if returned and corpus.read(root + 'load-trace.tsv').decode() != f'{file}\t{md5(original).hexdigest()}\n':
            raise ValueError(f'Computed example has a different loader trace in {file}')
        if not returned and report['original_diagnostic']:
            if corpus.read(root + 'original-load-diagnostic.txt').decode().strip() != report['original_diagnostic']:
                raise ValueError(f'Computed example has a different original diagnostic in {file}')
        markers = [line for line in transcript if line.startswith(b'MIZ3_TUPLE_THEOREM\t')]
        if len(markers) != len(report['theorem_components']):
            raise ValueError(f'Computed example has an incomplete theorem transcript in {file}')
        for component in report['theorem_components']:
            start, end = component['original_range']
            if (not 0 <= start < end <= len(original) or
                    component['member'] != f'sequents/{start}-{end}.sequent' or
                    sha256(original[start:end]).hexdigest() != component['original_call_sha256']):
                raise ValueError(f'Computed theorem does not match the original call at {file}:{start}')
            sequent = corpus.read(root + component['member'])
            marker = f'MIZ3_TUPLE_THEOREM\t{start}\t{end}\t{md5(sequent).hexdigest()}'.encode()
            if sha256(sequent).hexdigest() != component['theorem_sequent_sha256'] or marker not in markers:
                raise ValueError(f'Computed theorem has a different sequent at {file}:{start}')
        examples[file].append(dict(report, evidence=member, transcript=root + 'original.log',
            reproduction_source=root + 'native-reproduction.ml', observer=root + 'original-tuple-observer.ml'))
    return examples


def prior_exact_binding_positions(ledger, pin, coverage):
    positions = defaultdict(set)
    if ledger is None:
        return positions
    with gzip.open(ledger, 'rt') as stream:
        for line in stream:
            record = json.loads(line)
            file = record['file']
            if (record['source_commit'] != pin or file not in coverage or
                    record['coverage']['original_sha256'] != coverage[file]['original_sha256']):
                raise ValueError(f'Prior exact call evidence has a different original source for {file}')
            for call in record['retained_literal_calls']:
                if 'original_call_sha256' not in call:
                    continue
                start, end = call['original_range']
                for binding in call.get('original_binding_positions', []):
                    if binding['independently_checked'] or binding['outstanding_attempt_selectors']:
                        key = file, start, end, call['original_call_sha256']
                        positions[key].add((binding['line'], binding['byte_column'], binding['name']))
    return positions


def archived_richter_interactive_replay(source, corpus, pin, coverage):
    member = REFERENCE + 'migration-evidence/richter-interactive-source-replay.zip'
    if member not in source.NameToInfo:
        return {}
    file = 'RichterHilbertAxiomGeometry/error-checking.ml'
    with ZipFile(BytesIO(source.read(member))) as archive:
        record = json.loads(archive.read('interactive-replay.json'))
        prefix = record['archived_run']
        original = [line.split('\t') for line in archive.read('original/phrases.tsv').decode().splitlines()]
        rewritten = [line.split('\t') for line in archive.read('rewritten/phrases.tsv').decode().splitlines()]
        expected = corpus.read(prefix + 'stock-comparison/ordinary-phrases.tsv')
        proofs = dict(line.split('\t') for line in archive.read('rewritten/embedded.tsv').decode().splitlines())
        selected = {row['selector'] for row in table(corpus, 'source-proofs.tsv') if selector_file(row['selector']) == file}
        failures = [(left[0], right[0]) for left, right in zip(original, rewritten) if left[1] == 'upstream exception']
        if (archive.testzip() is not None or record['file'] != file or record['source_commit'] != pin or
                record['original_source_sha256'] != coverage[file]['original_sha256'] or
                record['rewritten_source_sha256'] != sha256(source.read('hol-light/' + file)).hexdigest() or
                record['phrase_count'] != len(original) or archive.read('original/phrases.tsv') != expected or
                [row[1:] for row in original] != [row[1:] for row in rewritten] or
                [int(first) for first, _ in failures] != record['expected_exception_lines'] or
                proofs != record['checked'] or proofs != dict.fromkeys(selected, 'checked') or
                any(archive.read(f'original/{first}.txt') != archive.read(f'rewritten/{last}.txt')
                    for first, last in failures) or
                b'MIZ3_RICHTER_PHRASES_COMPLETE' not in archive.read('original/native.log').splitlines() or
                b'MIZ3_INLINE_COMPLETE' not in archive.read('rewritten/native.log').splitlines()):
            raise ValueError(f'Interactive phrase replay disagrees for {file}')
    return {file: [dict(record, evidence=member,
                        replay=['python3', 'handoff/replay_richter_error_examples.py', '--stock', 'STOCK',
                                '--tree', 'EDITION', '--corpus', 'CORPUS', '--out', 'NEW_REPLAY'])]}


def archived_original_load_limits(source, pin, coverage):
    results = defaultdict(list)
    prefix = REFERENCE + 'migration-evidence/'
    for member in sorted(source.NameToInfo):
        if not (member.startswith(prefix) and member.endswith('-original-load-limit.zip')):
            continue
        with ZipFile(BytesIO(source.read(member))) as archive:
            record = json.loads(archive.read('load-limit.json'))
            file, driver = record['file'], record['driver']
            expected = {entry: coverage[entry]['original_sha256'] for entry in (driver, file)}
            driver_phrase = f'loadt {json.dumps(driver)};;'
            source_phrase = f'loadt {json.dumps(file)};;'
            if (archive.testzip() is not None or record['source_commit'] != pin or record['files'] != expected
                    or record['reproduction_phrases'] != [driver_phrase, source_phrase]):
                raise ValueError(f'Original load limit has a different loading context for {file}')
            with ZipFile(BytesIO(archive.read('observed-attempt.zip'))) as attempt:
                profile = json.loads(attempt.read('profile.json'))
                log = attempt.read('original.log')
                completed = re.findall(rb'(?m)^val __miz3_expression_(\d+)_\d+ : thm', log)
                if (attempt.testzip() is not None or profile['roots'] != [file]
                        or attempt.read('status.txt') != b'source load timeout\n'
                        or 'original-loaded.ok' in attempt.NameToInfo
                        or int(attempt.read('original.timeout')) != record['observed_load_budget_seconds']
                        or not completed or int(completed[-1]) != record['last_completed_observed_expression_line']):
                    raise ValueError(f'Original native attempt does not substantiate the load limit for {file}')
            control = json.loads(archive.read('ordinary-control.json'))
            if (control['source_commit'] != pin or control['files'] != expected or control['file'] != file
                    or control['driver'] != driver or control['outcome'] != 'source load timeout'
                    or not control['driver_returned'] or control['source_returned']
                    or control['source_elapsed_seconds'] < control['time_budget_seconds']
                    or sha256(archive.read('ordinary-control.log')).hexdigest() != record['ordinary_control_log_sha256']):
                raise ValueError(f'Original source control does not substantiate the load limit for {file}')
            comparison = archived_rewritten_load_comparison(archive, record)
        results[file].append(dict(record, evidence=member, ordinary_control_budget_seconds=control['time_budget_seconds'],
                                  **({'rewritten_load_comparison': comparison} if comparison else {})))
    return results


def archived_rewritten_load_comparison(archive, control):
    metadata = 'comparison/reproduction.json'
    if metadata not in archive.NameToInfo:
        return None
    record = json.loads(archive.read(metadata))
    folder = 'comparison/'
    expected_members = {name.removeprefix(folder) for name in archive.NameToInfo
                        if name.startswith(folder) and name != metadata}
    if record['members'].keys() != expected_members or any(
        sha256(archive.read(folder + name)).hexdigest() != digest for name, digest in record['members'].items()
    ):
        raise ValueError(f'Archived rewritten load comparison differs for {control["file"]}')
    probe = json.loads(archive.read(folder + 'probe.json'))
    full = json.loads(archive.read(folder + 'verification.json'))
    original = archive.read(folder + 'original.ml')
    rewritten = archive.read(folder + 'rewritten.ml')
    driver = archive.read(folder + 'original-driver.ml')
    driver_prefix = archive.read(folder + 'original-driver-prefix.ml')
    phrase = archive.read(folder + 'original-phrase.ml')
    first, last = probe['original_range']
    file, driver_name = control['file'], control['driver']
    if (probe['source_commit'] != full['source_commit'] or full['source_commit'] != control['source_commit']
            or probe['file'] != file or probe['driver'] != full['original_loading_driver'] or probe['driver'] != driver_name
            or probe['original_sha256'] != full['original_source_sha256']
            or probe['original_sha256'] != control['files'][file] or sha256(original).hexdigest() != probe['original_sha256']
            or probe['driver_sha256'] != full['original_driver_sha256']
            or probe['driver_sha256'] != control['files'][driver_name] or sha256(driver).hexdigest() != probe['driver_sha256']
            or full['loads'] != [file] or full['files'] != {file: sha256(rewritten).hexdigest()}
            or not driver.startswith(driver_prefix) or sha256(driver_prefix).hexdigest() != probe['driver_prefix_sha256']
            or not 0 <= first < last <= len(original) or original[first:last] != phrase or not phrase.endswith(b';;')
            or original[:last] != rewritten[:last] or sha256(phrase).hexdigest() != probe['sha256']
            or original[:first].count(b'\n') + 1 != probe['position']):
        raise ValueError(f'Rewritten load or isolated phrase differs from the original context for {file}')
    full_log = archive.read(folder + 'verified.log')
    results = full_log.split(b'- : thm =')
    budget = int(archive.read(folder + 'verified.timeout'))
    if (len(results) <= 1 or record['last_returned_expression_line'] != control['last_completed_observed_expression_line']
            or record['last_returned_expression_line'] >= probe['position']
            or not re.search(record['last_returned_expression_pattern'].encode(), results[-1], re.DOTALL)
            or budget < control['observed_load_budget_seconds'] or budget != record['rewritten_budget_seconds']
            or archive.read(folder + 'returned-files.tsv') or archive.read(folder + 'embedded.tsv')
            or probe['outcome'] != 'timeout' or probe['elapsed_seconds'] < probe['time_budget_seconds']
            or sha256(archive.read(folder + 'probe.log')).hexdigest() != probe['log_sha256']):
        raise ValueError(f'Rewritten load comparison lacks a reproduced timeout for {file}')
    return dict(reproduction=metadata, rewritten_sha256=full['files'][file], rewritten_budget_seconds=budget,
                last_returned_expression_line=record['last_returned_expression_line'],
                isolated_original_phrase_line=probe['position'], isolated_original_phrase_sha256=probe['sha256'],
                isolated_original_phrase_budget_seconds=probe['time_budget_seconds'],
                isolated_original_phrase_context=probe['context'])


def archived_jordan_rejections(source, pin, coverage):
    member = REFERENCE + 'migration-evidence/jordan-original-inline-rejections.zip'
    if member not in source.NameToInfo:
        return {}
    with ZipFile(BytesIO(source.read(member))) as archive:
        record = json.loads(archive.read('reproduction.json'))
        file, driver = record['file'], record['driver']
        if (file != 'Jordan/jordan_curve_theorem.ml' or driver != 'Jordan/make.ml'
                or record['source_commit'] != pin or any(record['original_files'][entry] != coverage[entry]['original_sha256']
                                                        for entry in (file,driver))
                or archive.testzip() is not None
                or record['members']['generated/' + file] != record['candidate_sha256']
                or set(record['members']) != archive.NameToInfo.keys() - {'reproduction.json'}
                or any(sha256(archive.read(path)).hexdigest() != digest for path,digest in record['members'].items())):
            raise ValueError(f'Archived original source rejection replay differs for {file}')
        prefix = archive.read('original-driver-prefix.ml')
        driver_source = source.read('hol-light/' + driver)
        if not driver_source.startswith(prefix + f'loadt "{file}";;\n'.encode()):
            raise ValueError(f'Archived source rejection replay has a different original prefix for {file}')
        results = json.loads(archive.read('probe-results.json'))
        rejected = dict(line.split('\t',1) for line in archive.read('probe-failures.tsv').decode().splitlines())
        checks = dict(line.split('\t',1) for line in archive.read('embedded.tsv').decode().splitlines())
        log = archive.read('probe.log').decode(errors='replace')
        failed = set(re.findall(r'(?m)^Embedded Miz3 proof failed at (\S+)$',log))
        if (failed != set(rejected) or rejected.keys() != set(results['fallback'])
                or checks != dict.fromkeys(results['matched'],'checked') or set(checks) & failed
                or len(checks) + len(failed) != record['attempted'] or 'MIZ3_INLINE_COMPLETE' not in log.splitlines()):
            raise ValueError(f'Archived source rejection replay does not account for every position in {file}')
    return {selector: dict(exception=error, evidence=member, transcript='probe.log', reproduction='reproduction.json')
            for selector,error in rejected.items()}


def archived_unplaced_proofs(source, corpus, checked, rejections=None):
    results = defaultdict(list)

    @cache
    def outcomes(member):
        return dict(line.split('\t', 1) for line in corpus.read(member).decode().splitlines())

    for line in source.read(REFERENCE + 'unplaced.tsv').decode().splitlines():
        selector, reason = line.split('\t', 1)
        if reason.startswith('repeat visit to '):
            continue
        proof = checked[selector]
        member = proof['proof']
        suffix = 'proofs/' + md5(selector.encode()).hexdigest() + '.miz'
        if not member.endswith(suffix):
            raise ValueError(f'Unexpected archived proof name for {selector}')
        run = member.removesuffix(suffix)
        receipt = run + 'disk.tsv'
        sequent = member.removesuffix('.miz') + '.sequent'
        serialized = corpus.read(sequent)
        if outcomes(receipt).get(selector) != 'checked' or sha256(serialized).hexdigest() != proof['sequent_sha256']:
            raise ValueError(f'Invalid independent proof receipt for {selector}')
        evidence = dict(proof=member, sequent=sequent, sequent_sha256=proof['sequent_sha256'],
                        proof_sha256=sha256(corpus.read(member)).hexdigest(), independent_check=receipt,
                        original_context=archived_profile_attempt(corpus, run))
        inventory = run + 'inventory.tsv'
        if inventory in corpus.NameToInfo and selector in outcomes(inventory):
            if outcomes(inventory)[selector] != md5(serialized).hexdigest():
                raise ValueError(f'Different original sequent for {selector}')
            evidence['original_inventory'] = inventory
        row = dict(selector=selector, reason=reason, evidence=evidence)
        if rejections is not None and selector in rejections:
            row['embedding_failure'] = rejections[selector]
        elif rejections and selector_file(selector) == 'Jordan/jordan_curve_theorem.ml' and reason == 'original proof retained after in-context checker error':
            raise ValueError(f'Missing original embedding failure for {selector}')
        results[selector_file(selector)].append(row)
    return results


def evidence_rows(source, corpus, state=None, spans=None, stock=None, evidence_spans=(), *, prior_evidence=None):
    pin = source.read(REFERENCE + 'revision.txt').decode().strip()
    if json.loads(corpus.read('summary.json'))['commit'] != pin:
        raise ValueError('The source release and proof corpus have different original revisions')
    cover = list(csv.DictReader(source.read(REFERENCE + 'original-file-coverage.csv').decode().splitlines()))
    coverage = {row['original_file']: row for row in cover}
    if len(coverage) != len(cover):
        raise ValueError('Duplicate original source in the coverage ledger')
    native = {row['file']: row for row in table(corpus, 'source-coverage.tsv')}
    released = {row['file']: row for row in table(source, REFERENCE + 'sources.tsv')}
    if coverage.keys() != native.keys() or coverage.keys() != released.keys():
        raise ValueError('Source ledgers enumerate different original files')
    bootstrap_loads = bootstrap_references(source, coverage)

    failures = group(cases(corpus, state), lambda row: selector_file(row['selector']))
    gaps = group(table(corpus, 'outstanding-profile-sequents.tsv'), lambda row: selector_file(row['selector']))
    source_errors = group(optional(corpus, 'source-exceptions.tsv'), lambda row: row['file'])
    ordinary_failures = archived_original_source_failures(source, corpus, pin, coverage, stock)
    load_limits = archived_original_load_limits(source, pin, coverage)
    computed_examples = archived_computed_examples(source, corpus, pin, coverage, stock)
    generators = group(optional(corpus, 'proof-generators.tsv'), lambda row: row['file'])
    original_native = group(optional(corpus, 'native-original-source-checks.tsv'), lambda row: row['file'])
    evidence_path = REFERENCE + 'migration-evidence/'
    generator_report = evidence_path + 'core-proof-generators.json'
    if generator_report in source.NameToInfo:
        report = json.loads(source.read(generator_report))
        probe = evidence_path + report['reproduction_source']
        transcript = evidence_path + report['ordinary_transcript']
        if (report['source_commit'] != pin or
                sha256(source.read(probe)).hexdigest() != report['reproduction_sha256'] or
                sha256(gzip.decompress(source.read(transcript))).hexdigest() != report['ordinary_transcript_sha256']):
            raise ValueError('Core proof generator evidence has a different revision or digest')
        with ZipFile(BytesIO(source.read(REFERENCE + 'bootstrap.zip'))) as bootstrap:
            original_files = set(bootstrap.namelist())
            for record in report['proof_generators']:
                file = record['file']
                original = bootstrap.read(file) if file in original_files else source.read('hol-light/' + file)
                start, stop = record['original_range']
                if (sha256(original).hexdigest() != record['original_sha256'] or
                        original[start:stop] != record['literal_call'].encode()):
                    raise ValueError(f'Original proof generator call does not match at {file}:{start}')
                generators[file].append(dict(record, reproduction_source=probe, ordinary_transcript=transcript))
    whole_file_errors = group(table(source, REFERENCE + 'source-load-failures.tsv'), lambda row: row['file'])
    window_receipts = defaultdict(list)
    window_checks = REFERENCE + 'source-window-checks.jsonl'
    if window_checks in source.NameToInfo:
        for line in source.read(window_checks).splitlines():
            window = json.loads(line)
            check = REFERENCE + 'checks/' + window['run']
            spec = json.loads(source.read(check + '.json'))
            window_receipts[window['file']].append(dict(window, load_files=spec['loads'],
                                                       proof_receipt=check + '.tsv'))
    site_scans = {row['file']: row for row in table(source, REFERENCE + 'proof-site-files.tsv')}
    retained_calls = group((row for row in table(source, REFERENCE + 'proof-sites.tsv')
                            if row['placement'] in ('original call retained', 'overlaps a checked replacement')),
                           lambda row: row['file'])
    positions, enclosing = call_binding_positions(spans, evidence_spans)
    earlier_positions = prior_exact_binding_positions(prior_evidence, pin, coverage)
    checked = {}
    for proof in table(corpus, 'proof-index.tsv'):
        checked.setdefault(proof['selector'], proof)
    interactive_checks = archived_richter_interactive_replay(source, corpus, pin, coverage)
    by_position = selector_positions(checked) if positions or earlier_positions else {}
    for member in sorted(source.NameToInfo):
        if member.startswith(evidence_path) and member.endswith('-runtime-generator.json'):
            generator = archived_generator(source, corpus, member, pin, coverage, retained_calls, state)
            generators[generator['file']].append(generator)
    presentations = {row['file']: row for row in table(source, REFERENCE + 'proof-presentation-by-source.tsv')}
    provenance_member = REFERENCE + 'proof-provenance-by-file.tsv'
    provenance = ({row['file']: row for row in table(source, provenance_member)}
                  if provenance_member in source.NameToInfo else {})
    if provenance and provenance.keys() != coverage.keys():
        raise ValueError('Proof provenance and coverage list different original files')
    typing_candidates = group(optional(source, REFERENCE + 'proof-typing-candidates.tsv'), lambda row: row['file'])
    rejections = archived_jordan_rejections(source, pin, coverage)
    unplaced = archived_unplaced_proofs(source, corpus, checked, rejections)

    upstream = {row['profile']: row for row in optional(corpus, 'profile-evidence.tsv')}
    profiles = defaultdict(list)
    listed_attempts = set()
    archived_attempt = cache(lambda prefix: archived_profile_attempt(corpus, prefix))
    for row in table(corpus, 'profiles.tsv'):
        attempts = [prefix for prefix in row['runs'].split('|') if prefix]
        listed_attempts.update(attempts)
        context = dict(row, archived_attempts=[archived_attempt(prefix) for prefix in attempts])
        if row['profile'] in upstream:
            context['upstream_evidence'] = upstream[row['profile']]
        for file in filter(None, row['entry_files'].split('|')):
            profiles[file].append(context)
    for member in sorted(corpus.NameToInfo):
        if not (member.startswith('runs/') and member.endswith('/profile.json') and member.count('/') == 3):
            continue
        prefix = member.removesuffix('profile.json')
        if prefix in listed_attempts:
            continue
        profile = json.loads(corpus.read(member))
        roots = [file for file in profile.get('roots', ()) if file in coverage]
        if roots and profile.get('profile'):
            attempt = archived_attempt(prefix)
            context = dict(profile=profile['profile'], status=attempt['status'], entry_files='|'.join(roots),
                           runs=prefix, archived_attempts=[attempt])
            listed_attempts.add(prefix)
            for file in roots:
                profiles[file].append(context)

    local_attempts = unobserved_local_calls(source, corpus, coverage, retained_calls, listed_attempts, stock)
    evidence_groups = (failures, gaps, unplaced, source_errors, ordinary_failures, generators, original_native, whole_file_errors, retained_calls,
                       typing_candidates, window_receipts)
    for evidence in evidence_groups:
        if missing := evidence.keys() - coverage.keys():
            raise ValueError(f'Archived evidence names a source outside the release: {min(missing)}')
    for file, counts in sorted(coverage.items()):
        placed = released[file]
        scan = site_scans[file]
        if (counts['original_sha256'] != placed['original_sha256'] or
                counts['original_sha256'] != scan['original_sha256'] or
                counts['independently_checked_positions'] != placed['embedded'] or
                bool(placed['complete_inline_runs']) != bool(int(counts['whole_rewritten_file_checked']))):
            raise ValueError(f'Source evidence disagrees for {file}')
        if len({row['selector'] for row in failures[file]}) != int(native[file]['observed_unresolved_bindings']):
            raise ValueError(f'Archived unresolved binding count disagrees for {file}')
        attempts = selector_positions(row['selector'] for row in failures[file])
        original_sequents = selector_positions(row['selector'] for row in gaps[file])

        def binding_evidence(line, column, name):
            key = f'@binding:{file}:{line}:{column}:{name}'
            return dict(line=line, byte_column=column, name=name,
                        outstanding_attempt_selectors=attempts.get(key, []),
                        outstanding_sequent_selectors=original_sequents.get(key, []),
                        independently_checked=[checked[s] for s in by_position.get(key, [])])

        for check in original_native[file]:
            if (check['original_sha256'] != counts['original_sha256'] or
                    any(check[field] not in corpus.NameToInfo for field in ('positions_file', 'loader', 'transcript', 'proof_receipt'))):
                raise ValueError(f'Original native proof evidence disagrees for {file}')
        calls = []
        for site in retained_calls[file]:
            start, end = int(site['original_start']), int(site['original_end'])
            if not 0 <= start < end <= int(counts['original_bytes']):
                raise ValueError(f'Retained proof call outside the original source at {file}:{start}')
            call = dict(original_range=[start, end], enclosing_bindings=site['enclosing_bindings'])
            if 'original_call_sha256' in site:
                call['original_call_sha256'] = site['original_call_sha256']
            if site['placement'] == 'overlaps a checked replacement':
                call['placement'] = site['placement']
                call['embedded_replacement_selectors'] = site['selectors'].split('|')
            direct = positions.get((file, start, end), set())
            key = file, start, end, call.get('original_call_sha256')
            carried = earlier_positions.get(key, set()) - direct
            bindings = [binding_evidence(*position) for position in sorted(direct)]
            # Keep parser locations from the preceding edition when this
            # corpus still contains the original proof or attempt they link.
            for position in sorted(carried):
                evidence = binding_evidence(*position)
                if evidence['independently_checked'] or evidence['outstanding_attempt_selectors']:
                    bindings.append(evidence)
            if bindings:
                call['original_binding_positions'] = bindings
            if missed := local_attempts.get((file, start)):
                call['unobserved_local_attempts'] = missed
            blocked = [receipt['evidence'] for receipt in ordinary_failures[file]
                       if start >= receipt['first_unreached_byte']]
            if blocked:
                call['earlier_original_load_failures'] = blocked
            outer_name = site['enclosing_bindings'].split('/', 1)[0]
            outer = [dict(binding_evidence(line, column, name), original_binding_range=[first, last])
                     for first, last, line, column, name in sorted(enclosing.get((file, outer_name), ()))
                     if 0 <= first <= start < end <= last <= int(counts['original_bytes'])
                     and (first, last) != (start, end)]
            if outer:
                call['enclosing_binding_positions'] = outer
            calls.append(call)
        if counts['literal_calls_found'] and len(calls) != (
                int(counts['literal_calls_found']) - int(counts['literal_calls_covered'])):
            raise ValueError(f'Retained proof call count disagrees for {file}')
        yield dict(source_commit=pin, file=file, coverage=counts, inventory=native[file],
                   proof_presentation=presentations.get(file), parser=scan,
                   proof_provenance=provenance.get(file),
                   proof_typing_candidates=typing_candidates[file],
                   parser_source_role=parser_source_role(source, file, scan),
                   bootstrap_source_role=(source_role(source, file, counts['original_sha256'], *BOOTSTRAP_ROLES[file])
                                          if file in BOOTSTRAP_ROLES else None),
                   bootstrap_loader_references=bootstrap_loads[file],
                   dependency_loader=(ordered_dependency_loader(source, file, coverage)
                       if file in ('Multivariate/make.ml', 'Multivariate/make_complex.ml') else None),
                   complete_file_receipts=placed['complete_inline_runs'].split(',') if placed['complete_inline_runs'] else [],
                   source_window_receipts=window_receipts[file],
                   entry_profiles=profiles[file], unplaced_checked_proofs=unplaced[file],
                   outstanding_attempts=failures[file], outstanding_original_sequents=gaps[file],
                   source_exceptions=source_errors[file], source_load_failures=whole_file_errors[file],
                   original_source_failures=ordinary_failures[file],
                   **({'original_source_load_limits': load_limits[file]} if file in load_limits else {}),
                   original_native_source_checks=original_native[file],
                   original_computed_examples=computed_examples[file],
                   proof_generators=generators[file], retained_literal_calls=calls,
                   **({'original_interactive_source_checks': interactive_checks[file]} if file in interactive_checks else {}))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--source', required=True, type=Path)
    parser.add_argument('--corpus', required=True, type=Path)
    parser.add_argument('--state', type=Path, help='restored checkpoint to verify exact runtime modules')
    parser.add_argument('--stock', type=Path, help='pinned original tree for validating local attempt positions')
    parser.add_argument('--spans', type=Path, help='original parser spans for linking retained calls to archived bindings')
    parser.add_argument('--evidence-spans', type=Path, action='append', default=[],
                        help='additional original parser spans for the file evidence ledger')
    parser.add_argument('--prior-evidence', type=Path, help='previous audited file evidence ledger')
    parser.add_argument('--file', help='emit the evidence for one original file')
    args = parser.parse_args()
    count = 0
    with ZipFile(args.source) as source, ZipFile(args.corpus) as corpus:
        for row in evidence_rows(source, corpus, args.state, args.spans, args.stock, args.evidence_spans,
                                 prior_evidence=args.prior_evidence):
            if args.file is None or args.file == row['file']:
                print(json.dumps(row, sort_keys=True))
                count += 1
    if not count:
        parser.error('No original source matched the requested file')

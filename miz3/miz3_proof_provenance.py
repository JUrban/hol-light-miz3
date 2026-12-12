"""Count automation and manual corrections for the exact published proof text."""

import argparse
from collections import Counter, defaultdict
import csv
from functools import cache
import gzip
from hashlib import md5, sha256
from io import StringIO
import json
from pathlib import Path
import re
from zipfile import ZipFile


PROOF_MEMBER = 'proof-provenance-by-proof.tsv'
FILE_MEMBER = 'proof-provenance-by-file.tsv'
HISTORY_MEMBER = 'proof-provenance-history.tsv'
METHOD_MEMBER = 'proof-provenance-method.txt'
ARCHIVE_MATCH_METHOD = b'exact-archive-matches\n'
ORIGINS = ('exporter_recorded', 'archived_automatic', 'hand_edited', 'upstream_miz3',
           'changed_after_export', 'unknown')
MANUAL = {'hand-edited', 'handwritten', 'manual', 'manual-correction', 'human-corrected'}
FILE_COLUMNS = ('file', 'proofs', *ORIGINS, 'repaired_source_context')
PROOF_COLUMNS = ('file', 'selector', 'proof_sha256', 'origin', 'repaired_source_context', 'evidence')


def tsv(columns, rows):
    return '\t'.join(columns) + '\n' + ''.join('\t'.join(map(str, row)) + '\n' for row in rows)


def table(archive, member, delimiter='\t'):
    return csv.DictReader(StringIO(archive.read(member).decode()), delimiter=delimiter)


def uses_archive_matches(archive, prefix):
    member = prefix + METHOD_MEMBER
    if member not in archive.NameToInfo:
        return False
    if archive.read(member) != ARCHIVE_MATCH_METHOD:
        raise ValueError('Unknown proof provenance method')
    return True


def matches_export_receipt(receipt, selector, proof, sequent):
    lines = receipt.decode().splitlines()
    fields = lines[0].split('\t') if len(lines) == 1 else []
    if (len(fields) != 3 or fields[0] != selector or
            any(re.fullmatch('[a-f0-9]{32}', digest) is None for digest in fields[1:])):
        raise ValueError(f'Invalid exporter receipt for {selector}')
    if md5(sequent).hexdigest() != fields[2]:
        raise ValueError(f'Exporter receipt identifies a different original proof or sequent for {selector}')
    return md5(proof).hexdigest() == fields[1]


class ProofProvenance:
    def __init__(self, corpus, files, archive_matches=False):
        names = corpus.NameToInfo
        self.by_file = {file: Counter() for file in files}
        self.proofs = []

        @cache
        def run(prefix):
            profile_name = prefix + 'profile.json'
            profile = json.loads(corpus.read(profile_name)) if profile_name in names else {}
            manifest = prefix + 'proofs/checked.tsv'
            flags = {}
            if manifest in names:
                for line in corpus.read(manifest).decode().splitlines():
                    selector, status, info, _ = line.split('\t', 3)
                    if status == 'checked':
                        flags[selector] = set(info.split(','))
            disk = prefix + 'disk.tsv'
            checked = set(corpus.read(disk).decode().splitlines()) if disk in names else set()
            return profile, flags, checked

        @cache
        def historical_producer(prefix):
            profile, _, _ = run(prefix)
            forks = profile.get('ordinary_forks_parent_and_child_pid', {})
            if not all(forks.get(role) for role in ('producer', 'reader')):
                return set(), {}
            paths = [prefix + name for name in ('proofs/results.tsv', 'proofs/checked.tsv', 'inventory.tsv',
                                                'original-loaded.ok', 'independent-loaded.ok')]
            if not all(path in names for path in paths):
                return set(), {}
            log = prefix + 'original.log'
            if log in names:
                transcript = corpus.read(log)
            elif log + '.gz' in names:
                transcript = gzip.decompress(corpus.read(log + '.gz'))
            else:
                return set(), {}
            markers = transcript.splitlines()
            if b'MIZ3_BATCH_COMPLETE' not in markers or not any(
                    re.fullmatch(rb'MIZ3_BATCH_BEGIN [0-9]+ source bindings', line) for line in markers):
                return set(), {}
            results = set(corpus.read(paths[0]).decode().splitlines())
            checks = results.intersection(corpus.read(paths[1]).decode().splitlines())
            inventory = dict(line.split('\t', 1) for line in corpus.read(paths[2]).decode().splitlines())
            return {line.split('\t', 1)[0] for line in checks}, inventory

        @cache
        def copies_by_sequent():
            copies = defaultdict(list)
            for entry in table(corpus, 'proof-index.tsv'):
                copies[entry['selector'], entry['sequent_sha256']].append(entry['proof'])
            return copies

        def archived_copy_origin(row):
            selector = row['selector']
            key = selector, row['sequent_sha256']
            expected_name = '/proofs/' + md5(selector.encode()).hexdigest() + '.miz'
            for member in copies_by_sequent().get(key, ()):
                if member == row['proof'] or not member.endswith(expected_name):
                    continue
                prefix = member.removesuffix(expected_name) + '/'
                profile, by_binding, checked = run(prefix)
                flags = by_binding.get(selector, set())
                if (f'{selector}\tchecked' not in checked or selector not in by_binding or
                        flags & (MANUAL | {'upstream-miz3', 'recovered-written-proof'}) or
                        'proof_typing_before_and_after' in profile):
                    continue
                receipt = member.removesuffix('.miz') + '.exported.tsv'
                if receipt not in names and not profile.get('ordinary_forks_parent_and_child_pid'):
                    continue
                proof = corpus.read(member)
                if sha256(proof).hexdigest() != row['proof_sha256']:
                    continue
                sequent = corpus.read(member.removesuffix('.miz') + '.sequent')
                if sha256(sequent).hexdigest() != row['sequent_sha256']:
                    continue
                if receipt in names:
                    if matches_export_receipt(corpus.read(receipt), selector, proof, sequent):
                        return 'exporter_recorded', receipt
                else:
                    produced, inventory = historical_producer(prefix)
                    if selector in produced and inventory.get(selector) == md5(sequent).hexdigest():
                        return 'archived_automatic', prefix + 'proofs/results.tsv'
            return 'unknown', ''

        seen = set()
        for row in table(corpus, 'source-proofs.tsv'):
            selector, member = row['selector'], row['proof']
            file = selector.split(':', 2)[1]
            if file not in self.by_file or selector in seen:
                raise ValueError(f'Invalid proof provenance position {selector}')
            seen.add(selector)
            prefix, stem = member.split('/proofs/', 1)
            if stem != md5(selector.encode()).hexdigest() + '.miz':
                raise ValueError(f'Proof provenance points to the wrong proof for {selector}')
            profile, flags, checked = run(prefix + '/')
            if f'{selector}\tchecked' not in checked:
                raise ValueError(f'Proof provenance requires an independent check for {selector}')
            flags = flags.get(selector, set())
            edited_context = int(bool(profile.get('source_compatibility')))
            evidence = prefix + '/proofs/checked.tsv'
            receipt = member.removesuffix('.miz') + '.exported.tsv'
            if flags & MANUAL:
                origin = 'hand_edited'
            elif 'upstream-miz3' in flags or row['presentation'] == 'upstream-miz3':
                origin = 'upstream_miz3'
            elif receipt in names:
                proof = corpus.read(member)
                sequent = corpus.read(member.removesuffix('.miz') + '.sequent')
                if (sha256(proof).hexdigest() != row['proof_sha256'] or
                        sha256(sequent).hexdigest() != row['sequent_sha256']):
                    raise ValueError(f'Exporter receipt identifies a different original proof or sequent for {selector}')
                emitted = matches_export_receipt(corpus.read(receipt), selector, proof, sequent)
                origin = 'exporter_recorded' if emitted else 'changed_after_export'
                evidence = receipt
            elif _archived_automatic(profile, flags, prefix, names):
                origin = 'archived_automatic'
                evidence = prefix + '/profile.json'
            else:
                origin, evidence = 'unknown', ''
                if 'recovered-written-proof' not in flags and 'proof_typing_before_and_after' not in profile:
                    produced, inventory = historical_producer(prefix + '/')
                    if selector in produced and selector in inventory:
                        sequent = corpus.read(member.removesuffix('.miz') + '.sequent')
                        if (md5(sequent).hexdigest() == inventory[selector] and
                                sha256(sequent).hexdigest() == row['sequent_sha256'] and
                                sha256(corpus.read(member)).hexdigest() == row['proof_sha256']):
                            origin = 'archived_automatic'
                            evidence = prefix + '/proofs/results.tsv'
                if origin == 'unknown' and archive_matches:
                    origin, evidence = archived_copy_origin(row)
            counts = self.by_file[file]
            counts['proofs'] += 1
            counts[origin] += 1
            counts['repaired_source_context'] += edited_context
            self.proofs.append((file, selector, row['proof_sha256'], origin, edited_context, evidence))
        self.proofs.sort()

    def file_rows(self):
        return [(file, *(counts[k] for k in FILE_COLUMNS[1:])) for file, counts in sorted(self.by_file.items())]

    def summary(self):
        return {key: sum(counts[key] for counts in self.by_file.values()) for key in FILE_COLUMNS[1:]}

    def report(self, member):
        if member == PROOF_MEMBER:
            return tsv(PROOF_COLUMNS, self.proofs)
        if member == FILE_MEMBER:
            return tsv(FILE_COLUMNS, self.file_rows())
        raise ValueError(f'Unknown proof provenance report {member}')

    def history(self, *previous):
        header = ('snapshot', *FILE_COLUMNS)
        entries = {}
        for content in previous:
            if not content:
                continue
            lines = content.splitlines()
            if lines[0].split('\t') != list(header):
                raise ValueError('Invalid proof provenance history header')
            for line in lines[1:]:
                fields = line.split('\t')
                if (len(fields) != len(header) or fields[1] not in self.by_file or
                        re.fullmatch('[0-9a-f]{64}', fields[0]) is None):
                    raise ValueError('Invalid proof provenance history row')
                counts = tuple(int(value) for value in fields[2:])
                if min(counts) < 0 or counts[0] != sum(counts[1:-1]) or counts[-1] > counts[0]:
                    raise ValueError('Invalid proof provenance history counts')
                key = tuple(fields[:2])
                if entries.setdefault(key, counts) != counts:
                    raise ValueError(f'Conflicting proof provenance history for {fields[1]}')
        # A stronger receipt for the same proof text can change its origin.
        snapshot = sha256(tsv(PROOF_COLUMNS[:-1], (row[:-1] for row in self.proofs)).encode()).hexdigest()
        for file, *counts in self.file_rows():
            key = snapshot, file
            if entries.setdefault(key, tuple(counts)) != tuple(counts):
                raise ValueError(f'Current proof provenance counts differ from history for {file}')
        return tsv(header, ((*key, *counts) for key, counts in entries.items()))


def _archived_automatic(profile, flags, prefix, names):
    if ('recovered-written-proof' in flags or 'proof_typing_before_and_after' in profile or
            prefix + '/toolchain-runtime.tsv' not in names):
        return False
    if all(profile.get(key) for key in ('ordinary_forks_parent_and_child_pid', 'inventory_sha256', 'source_commit')):
        return True
    if profile.get('presentation_renderer') and any(flag.startswith('readable-') for flag in flags):
        return True
    return (prefix.startswith('runs/corpus/') and prefix + '/proofs/results.tsv' in names and
            prefix + '/profile.json' in names)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--source', required=True, type=Path)
    parser.add_argument('--corpus', required=True, type=Path)
    parser.add_argument('--by-proof', action='store_true')
    args = parser.parse_args()
    with ZipFile(args.source) as source, ZipFile(args.corpus) as corpus:
        coverage = table(source, 'hol-light/miz3-reference/original-file-coverage.csv', ',')
        report = ProofProvenance(corpus, [row['original_file'] for row in coverage],
                                 archive_matches=uses_archive_matches(source, 'hol-light/miz3-reference/'))
        print(report.report(PROOF_MEMBER if args.by_proof else FILE_MEMBER), end='')

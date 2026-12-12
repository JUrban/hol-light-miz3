#!/usr/bin/env python3
"""Measure candidates for reusing hol2mg statements in one checked Miz3 edition.

Only the original sequent and the profile manifests are compared. A match is
a lookup hint for the worker. Use the actual profile and typed terms before reuse.
"""
import argparse
from collections import Counter, defaultdict
import csv
from hashlib import md5, sha256
import json
from pathlib import Path
import sys
from zipfile import ZipFile

PROFILES = ('core', 'standard', 'mv_vectors', 'multivariate')
PUBLIC = {'exact_native', 'transport_required', 'generalization_required', 'native_reuse'}


class Sequent:
    """Read Miz3_source_inventory.sequent and reproduce Hol2mg.hash_of_sequent."""

    def __init__(self, data):
        self.data = data
        self.i = 0
        self.invented = {}

    def next_byte(self):
        value = self.data[self.i:self.i+1]
        if not value:
            raise ValueError('truncated sequent')
        self.i += 1
        return value

    def atom(self):
        end = self.data.index(b':', self.i)
        length = int(self.data[self.i:end])
        self.i = end + 1 + length
        if length < 0 or self.i > len(self.data):
            raise ValueError('invalid length')
        return self.data[end+1:self.i]

    def ty(self):
        tag = self.next_byte()
        name = self.atom()
        if tag == b'v':
            if name.startswith(b'?'):
                number = self.invented.setdefault(name, len(self.invented))
                name = b'?' + str(number).encode()
            return b"'" + name
        if tag != b't' or self.next_byte() != b'[':
            raise ValueError('bad HOL type')
        args = []
        while self.data[self.i:self.i+1] != b']':
            args.append(self.ty())
        self.i += 1
        return name + b'(' + b','.join(args) + b')' if args else name

    def term(self, depth=0):
        tag = self.next_byte()
        if tag == b'b':
            level = int(self.atom())
            if not 0 <= level < depth:
                raise ValueError('out-of-scope bound variable')
            return b'#' + str(depth - 1 - level).encode()
        if tag in (b'f', b'c'):
            start = self.i
            self.atom()
            name = self.data[start:self.i]
            prefix = b'V' if tag == b'f' else b'K'
            return prefix + name + b':' + self.ty()
        if tag == b'l':
            return b'(\\' + self.ty() + b'.' + self.term(depth + 1) + b')'
        if tag == b'a':
            return b'(' + self.term(depth) + b' ' + self.term(depth) + b')'
        raise ValueError('bad HOL term')

    def key(self):
        conclusion = self.term()
        hypotheses = []
        while self.i < len(self.data):
            if self.next_byte() != b'\n':
                raise ValueError('bad hypothesis separator')
            hypotheses.append(self.term())
        canonical = b' ; '.join(sorted(hypotheses)) + b' |- ' + conclusion
        return md5(canonical).hexdigest(), len(hypotheses)


def index_manifests(root, pin):
    index = defaultdict(list)
    for profile in PROFILES:
        path = root / 'generated/manifests' / (profile + '.manifest.json')
        manifest = json.loads(path.read_bytes())
        if (manifest['profile'], manifest['hol_light_commit']) != (profile, pin):
            raise ValueError(f'profile or source revision mismatch in {path}')
        for item in manifest['items']:
            index[item['hash']].append((profile, item))
    return index


def classify(matches, name, file, line):
    public = [(p, item) for p, item in matches if item['status'] in PUBLIC and item.get('statement')]
    named = [(p, item) for p, item in public if name in item['aliases'] or name == item['source_name']]
    located = [(p, item) for p, item in named
               if item['src_file'] == file and str(item['src_line']) == line]
    if located:
        return 'same_site', located
    if named:
        return 'same_name_or_alias', named
    if public:
        return 'digest_only', public
    if matches:
        return 'no_public_statement', matches
    return 'no_digest_match', []


def serialize_core(item):
    """Independently convert the committed core IR back to Miz3's byte format."""
    def atom(text):
        value = text.encode()
        return str(len(value)).encode() + b':' + value

    def ty(t):
        if t[0] == 'v':
            return b'v' + atom(t[1])
        if t[0] == 'c':
            return b't' + atom(t[1]) + b'[' + b''.join(ty(a) for a in t[2]) + b']'
        raise ValueError('bad type in core export')

    def term(t, depth=0):
        if t[0] == 'B' and 0 <= t[1] < depth:
            return b'b' + atom(str(depth - 1 - t[1]))
        if t[0] in ('K', 'V'):
            tag = b'c' if t[0] == 'K' else b'f'
            return tag + atom(t[1]) + ty(t[2])
        if t[0] == 'L':
            return b'l' + ty(t[2]) + term(t[3], depth + 1)
        if t[0] == 'A':
            return b'a' + term(t[1], depth) + term(t[2], depth)
        raise ValueError('bad term in core export')

    return b'\n'.join([term(item['concl']), *sorted(term(h) for h in item['hyps'])])


def verify_corpus(path, ref):
    """Check that the proof paths in this source edition resolve to the claimed bytes."""
    examples = Path(__file__).resolve().parent / 'examples'
    fixtures = {}
    for mg in examples.glob('*.mg'):
        line = mg.read_text().splitlines()[0]
        fixtures[line.split()[-1]] = mg.with_suffix('.miz').read_bytes()
    checked = 0
    with ZipFile(path) as archive, (ref/'source-proofs.tsv').open() as stream:
        for record in csv.DictReader(stream, delimiter='\t'):
            proof = archive.read(record['proof'])
            if sha256(proof).hexdigest() != record['proof_sha256']:
                raise ValueError('proof mismatch for ' + record['selector'])
            if fixtures.get(record['selector']) == proof:
                checked += 1
    print(f'{checked}/{len(fixtures)} bundled examples have identical source proof bytes', file=sys.stderr)


def measure(ref, index, core, out):
    counts = Counter()
    core_checks = Counter()
    seen = set()
    with (ref/'correspondence.jsonl').open() as stream:
        sites = {}
        for row in map(json.loads, stream):
            selector = row['selector']
            if selector in sites:
                raise ValueError('duplicate selector ' + selector)
            sites[selector] = row
    writer = csv.writer(out, delimiter='\t', lineterminator='\n')
    writer.writerow(['selector', 'presentation', 'hypotheses', 'hol2mg_md5', 'match', 'profile_name_status'])
    with ZipFile(ref/'original-sequents.zip') as archive, (ref/'source-proofs.tsv').open() as stream:
        for record in csv.DictReader(stream, delimiter='\t'):
            selector = record['selector']
            site = sites[selector]
            kind, file, line, col, name, visit = selector.split(':')
            if kind != '@binding' or site['file'] != file or selector in seen:
                raise ValueError('inconsistent position ' + selector)
            seen.add(selector)
            data = archive.read(md5(selector.encode()).hexdigest() + '.sequent')
            if sha256(data).hexdigest() != record['sequent_sha256'] or site['proof_sha256'] != record['proof_sha256']:
                raise ValueError('inconsistent digest for ' + selector)
            key, hypotheses = Sequent(data).key()
            category, best = classify(index.get(key, []), name, file, line)
            if category == 'same_site' and any(p == 'core' for p, _ in best):
                exact = serialize_core(core[key]) == data
                core_checks['identical' if exact else 'different'] += 1
            choices = '|'.join(f"{p}/{i['name']}/{i['status']}" for p, i in best)
            writer.writerow([selector, record['presentation'], hypotheses, key, category, choices])
            counts[category] += 1
    if seen != sites.keys():
        raise ValueError('incomplete source index')
    return counts, core_checks


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('miz3', type=Path, help='root of the checked source edition')
    parser.add_argument('hol2mg', type=Path, help='root of the translator checkout')
    parser.add_argument('--corpus', type=Path, help='also validate every indexed .miz proof in the matching ZIP')
    args = parser.parse_args()
    ref = args.miz3/'miz3-reference'
    pin = (ref/'revision.txt').read_text().strip()
    profiles = index_manifests(args.hol2mg, pin)
    with (args.hol2mg/'generated/internal/core.jsonl').open() as stream:
        core = {r['hash']: r for r in map(json.loads, stream) if r['kind'] == 'theorem'}
    if args.corpus:
        verify_corpus(args.corpus, ref)
    summary, core_checks = measure(ref, profiles, core, sys.stdout)
    print(json.dumps(dict(hol_light=pin, positions=sum(summary.values()), matches=summary, core_byte_checks=core_checks), indent=2),
          file=sys.stderr)

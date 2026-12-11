"""Count explicit atom types in checked, saved Miz3 proof text."""

from collections import Counter, defaultdict
from hashlib import sha256
import re


# Both HOL print_atom and Miz3's explicit printer enclose typed atoms in
# parentheses. Binder and infix spellings can have another pair around the atom.
# Match the lexer classes in printer.ml, including symbolic underscore tails.
WORD = rb"[a-zA-Z0-9']+"
OPERATOR = rb"[\\!@#$%^&*+|<=>/?~.:-]+"
TOKEN = rb'(?:' + WORD + rb'|' + OPERATOR + rb')'
TAIL = rb'(?:_+' + TOKEN + rb')*_*'
WORD_ATOM = rb'(?:' + WORD + TAIL + rb'|_+(?:' + TOKEN + TAIL + rb')?)'
SYMBOL_ATOM = OPERATOR + TAIL
ATOM = rb'(?:' + WORD_ATOM + rb'|' + SYMBOL_ATOM + rb')'
TYPE_START = rb'\s*(?=[a-zA-Z0-9_\x27?(])'
SYNTAX = re.compile(
    rb'(?P<string>"(?:[^"\\]|\\[\s\S])*")'
    rb'|(?P<line_comment>::[^\n]*)'
    rb'|(?P<block_comment>\(\*(?!(?:' + SYMBOL_ATOM + rb')?\s*\)))'
    rb'|\(\s*(?:\(\s*(?P<wrapped>' + ATOM + rb')\s*\)\s*'
    rb'|(?P<word>' + WORD_ATOM + rb')\s*|(?P<operator>' + SYMBOL_ATOM + rb')\s+)'
    rb':' + TYPE_START
)
BLOCK_DELIMITER = re.compile(rb'\(\*|\*\)')


def typed_symbols(body):
    """Count the actual parenthesized spellings of typed atoms by symbol."""
    counts = Counter()
    start = 0
    while True:
        for match in SYNTAX.finditer(body, start):
            if match.lastgroup == 'block_comment':
                start = match.end()
                break
            symbol = match['wrapped'] or match['word'] or match['operator']
            if symbol is not None:
                counts[symbol.decode('ascii')] += 1
        else:
            return counts
        depth = 1
        for delimiter in BLOCK_DELIMITER.finditer(body, start):
            depth += 1 if delimiter[0] == b'(*' else -1
            if depth == 0:
                start = delimiter.end()
                break
        else:
            return counts


REPORTS = {
    'proofs': 'proof-typing-by-proof.tsv',
    'proof-symbols': 'proof-typing-symbols-by-proof.tsv',
    'files': 'proof-typing-by-file.tsv',
    'file-symbols': 'proof-typing-symbols-by-file.tsv',
    'symbols': 'proof-typing-symbols.tsv',
}
FILE_HEADER = 'file\tproofs\ttyped_symbols\tdistinct_symbols'
HISTORY_MEMBER = 'proof-typing-history.tsv'
HISTORY_HEADER = 'proof_snapshot_sha256\t' + FILE_HEADER


def table(header, rows):
    return header + '\n' + ''.join('\t'.join(map(str, row)) + '\n' for row in rows)


def frequencies(counts):
    return sorted(counts.items(), key=lambda item: (-item[1], item[0]))


class TypingStats:
    def __init__(self):
        self.proofs = {}
        self.by_file = defaultdict(Counter)
        self.proofs_per_file = Counter()

    def add(self, row, body):
        file, selector = row['file'], row['selector']
        if (file, selector) in self.proofs:
            raise ValueError(f'Duplicate proof typing entry: {selector}')
        counts = typed_symbols(body)
        self.proofs[file, selector] = row['proof_sha256'], counts
        self.by_file[file].update(counts)
        self.proofs_per_file[file] += 1

    def snapshot(self):
        digest = sha256()
        for (file, selector), (proof_digest, _) in sorted(self.proofs.items()):
            digest.update(f'{file}\t{selector}\t{proof_digest}\n'.encode())
        return digest.hexdigest()

    def file_rows(self):
        for file in sorted(self.by_file, key=lambda file: (-self.by_file[file].total(), file)):
            counts = self.by_file[file]
            yield file, self.proofs_per_file[file], counts.total(), len(counts)

    def report(self, kind):
        if kind == 'proofs':
            rows = ((file, selector, counts.total(), len(counts))
                    for (file, selector), (_, counts) in self.proofs.items())
            return table('file\tselector\ttyped_symbols\tdistinct_symbols',
                         sorted(rows, key=lambda row: (-row[2], row[0], row[1])))
        if kind == 'proof-symbols':
            return table('file\tselector\tsymbol\tcount', (
                (file, selector, symbol, count)
                for (file, selector), (_, counts) in sorted(self.proofs.items())
                for symbol, count in frequencies(counts)))
        if kind == 'files':
            return table(FILE_HEADER, self.file_rows())
        if kind == 'file-symbols':
            return table('file\tsymbol\tcount', (
                (file, symbol, count) for file, counts in sorted(self.by_file.items())
                for symbol, count in frequencies(counts)))
        if kind == 'symbols':
            totals = Counter()
            for counts in self.by_file.values():
                totals.update(counts)
            return table('symbol\tcount', frequencies(totals))
        raise ValueError(f'Unknown proof typing table: {kind}')

    def compare(self, baseline):
        """Compare only selectors that occur in both snapshots."""
        pairs = []
        for file, selector in self.proofs.keys() & baseline.proofs.keys():
            before = baseline.proofs[file, selector][1].total()
            after = self.proofs[file, selector][1].total()
            pairs.append((file, selector, before, after, after - before))
        return table('file\tselector\tbaseline_typed_symbols\tcurrent_typed_symbols\tdelta',
                     sorted(pairs, key=lambda row: (row[-1], row[0], row[1])))

    def history(self, *previous):
        """Merge previously measured snapshots with this edition's file totals."""
        entries = {}
        snapshot = self.snapshot()
        for text in (*previous, table(HISTORY_HEADER, (
                (snapshot, *row) for row in self.file_rows()))):
            header, *lines = text.splitlines()
            if header != HISTORY_HEADER:
                raise ValueError('Different typing history header')
            for line in lines:
                snapshot, file, *counts = line.split('\t')
                key = snapshot, file
                row = (*key, *map(int, counts))
                if key in entries and entries[key] != row:
                    raise ValueError(f'Conflicting typing history for {snapshot} and {file}')
                entries[key] = row
        return table(HISTORY_HEADER, entries.values())

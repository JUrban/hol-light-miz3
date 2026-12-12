#!/usr/bin/env python3
"""Replay Richter's interactive error examples in their original phrase order."""
import argparse
from contextlib import closing, nullcontext
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
from zipfile import ZipFile

repository = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(repository / 'miz3'))
from run_hol_miz3 import ml_string, session
from verify_miz3_sources import verify_script


SOURCE = 'RichterHilbertAxiomGeometry/error-checking.ml'
RUN = 'runs/repair-wave-273-readable-working-examples/3485fcd3162fdf4c6f61/'
REFERENCE = 'miz3-reference'
MARKER = 'MIZ3_RICHTER_PHRASES_COMPLETE'


def load_observer(output, program):
    inputs = ('miz3_source_expression.ml', 'miz3_source_inventory.ml')
    for module in inputs:
        needs = f'needs "miz3/{module}";;'
        if program.count(needs) != 1:
            raise ValueError(f'The archived phrase observer has a different setup for {module}')
        program = program.replace(needs, f'loadt {ml_string(repository / "miz3" / module)};;')
    relative = 'let path=Filename.concat !hol_dir file in'
    if program.count(relative) != 1:
        raise ValueError('The archived observer has a different source path lookup')
    program = program.replace(relative, 'let path=file in')
    (output / 'phrases.ml').write_text(program)
    return f'loadt {ml_string(output / "phrases.ml")};;\n'


def phrase_replay(path, output):
    return (f'Miz3_error_examples.run {ml_string(path)} {ml_string(output)} (fun _ _ -> ());\n'
            f'print_newline (); print_endline "{MARKER}"')


def phrase_rows(path):
    return [line.split('\t') for line in path.read_text().splitlines()]


def stage_article(tree, output):
    staged = output / 'article'
    article = staged / SOURCE
    article.parent.mkdir(parents=True)
    article.symlink_to(tree / SOURCE)
    reference = staged / REFERENCE
    reference.mkdir()
    published = tree / REFERENCE
    for member in ('original-sequents.zip', 'prerequisites'):
        path = published / member
        if path.exists():
            (reference / member).symlink_to(path, target_is_directory=path.is_dir())
    rows = (published / 'correspondence.jsonl').read_text().splitlines()
    (reference / 'correspondence.jsonl').write_text(''.join(row + '\n' for row in rows if json.loads(row)['file'] == SOURCE))
    return staged, reference


def run_phrases(stock, worker, output, commands, marker):
    commands = 'use_file_raise_failure := true;;\n' + commands
    log = output / 'native.log'
    if worker is None:
        session(stock, commands, log, marker)
    else:
        done = output / 'native.ok'
        if not worker.wait(worker.start(output, commands, 'native'), loading=done, load_seconds=300):
            raise RuntimeError(f'HOL did not complete. See {log}')
        if not any(line.strip() == marker for line in log.read_text(errors='replace').splitlines()):
            raise RuntimeError(f'Native phrase replay did not reach its completion marker. See {log}')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--stock', type=Path, required=True, help='built pinned HOL Light checkout')
    parser.add_argument('--tree', type=Path, required=True, help='extracted checked source edition')
    parser.add_argument('--corpus', type=Path, required=True, help='paired checked corpus ZIP')
    parser.add_argument('--out', type=Path, required=True, help='new replay directory')
    args = parser.parse_args()
    stock, tree, out = (path.resolve() for path in (args.stock, args.tree, args.out))
    original = stock / SOURCE
    reference = tree / REFERENCE
    revision = (reference / 'revision.txt').read_text().strip()
    original_bytes = original.read_bytes()
    if original_bytes != subprocess.check_output(['git', 'show', f'{revision}:{SOURCE}'], cwd=stock):
        raise ValueError('The built checkout does not contain the pinned original source')
    out.mkdir()
    before, after = out / 'original', out / 'rewritten'
    before.mkdir()
    after.mkdir()
    with ZipFile(args.corpus) as archive:
        archived = json.loads(archive.read(RUN + 'profile.json'))
        if archived['roots'] != [SOURCE] or archived['source_sha256'] != sha256(original_bytes).hexdigest():
            raise ValueError('The archived original phrase inventory belongs to a different source')
        (out / 'archived-phrases.tsv').write_bytes(archive.read(RUN + 'stock-comparison/ordinary-phrases.tsv'))
        setup = load_observer(out, archive.read(RUN + 'stock-comparison/phrases.ml').decode())
        saved = dict(tuple(line.split('\t')) for line in archive.read(RUN + 'disk.tsv').decode().splitlines())
    staged, staged_reference = stage_article(tree, out)
    code = verify_script(staged, staged_reference, after, [SOURCE], [SOURCE], stock=stock, runtime=tree, step_seconds=360)
    directive = f'needs {ml_string(SOURCE)};\n'
    if code.count(directive) != 1:
        raise ValueError('The checker did not select the original interactive file')
    rewritten = tree / SOURCE
    warm = nullcontext()
    if os.environ.get('MIZ3_DMTCP_CACHE'):
        from hol_miz3_worker import WarmHOL
        warm = closing(WarmHOL(stock, out, False, checkpoint_preparation=''))
    with warm as worker:
        run_phrases(stock, worker, before, setup + phrase_replay(original, before) + ';;\n', MARKER)
        original_rows = phrase_rows(before / 'phrases.tsv')
        if original_rows != phrase_rows(out / 'archived-phrases.tsv'):
            raise ValueError('The fresh original phrase outcomes or theorem sequents differ from the archive')
        run_phrases(stock, worker, after, setup + code.replace(
            directive, phrase_replay(rewritten, after) + ';\n'), 'MIZ3_INLINE_COMPLETE')
    rewritten_rows = phrase_rows(after / 'phrases.tsv')
    embedded = dict(tuple(line.split('\t')) for line in (after / 'embedded.tsv').read_text().splitlines())
    if embedded != saved or [r[1:] for r in original_rows] != [r[1:] for r in rewritten_rows]:
        raise ValueError('The rewritten interactive sequence has a different phrase outcome or theorem sequent')
    differences = []
    for old, new in zip(original_rows, rewritten_rows):
        if old[1] == 'upstream exception':
            old_path, new_path = before / (old[0] + '.txt'), after / (new[0] + '.txt')
            if old_path.read_bytes() != new_path.read_bytes():
                differences.append(int(old[0]))
    if differences:
        raise ValueError(f'The original intentional diagnostic changed at lines {differences}')
    receipt = dict(file=SOURCE, source_commit=revision, original_source_sha256=archived['source_sha256'],
                   rewritten_source_sha256=sha256(rewritten.read_bytes()).hexdigest(),
                   archived_run=RUN, phrase_count=len(original_rows), checked=embedded,
                   expected_exception_lines=[int(r[0]) for r in original_rows if r[1]=='upstream exception'])
    (out / 'interactive-replay.json').write_text(json.dumps(receipt, indent=2, sort_keys=True) + '\n')
    print(f'{len(embedded)} embedded sequents and all {len(original_rows)} interactive phrase outcomes matched')


if __name__ == '__main__':
    main()

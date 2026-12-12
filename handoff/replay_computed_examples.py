#!/usr/bin/env python3
"""Replay archived Formal Inequalities source calls with their exact HOL sequents."""
import argparse
from hashlib import md5, sha256
import json
import os
from pathlib import Path
import subprocess
import sys
from zipfile import ZipFile

repository = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(repository / 'miz3'))
from run_hol_miz3 import ml_string, session

EXAMPLES = 'Formal_ineqs/examples_other.hl'
FLOAT_DATA = 'Formal_ineqs/tests/float_data.hl'
ARCHIVES = ('runs/formal-original-computed-examples/', 'runs/formal-original-float-data-with-logging/')
MARKER = 'MIZ3_COMPUTED_EXAMPLES_COMPLETE'


def archived_run(corpus, file, logging):
    matches = []
    for member in corpus.namelist():
        if member.startswith(ARCHIVES) and member.endswith('/profile.json'):
            record = json.loads(corpus.read(member))
            if record['roots'] == [file] and bool(record.get('original_option')) == logging:
                matches.append((member.removesuffix('profile.json'), record))
    if len(matches) != 1:
        raise ValueError(f'Expected one archived source run for {file} with logging {logging}')
    return matches[0]


def prepare(corpus, prefix, record, stock, output):
    file, = record['roots']
    original = (stock / file).read_bytes()
    driver = (stock / record['driver']).read_bytes()
    first, end = record['driver_prefix_range']
    driver_prefix = corpus.read(prefix + 'original-verifier-driver-prefix.ml')
    if (sha256(original).hexdigest() != record['original_source_sha256'] or
            first != 0 or driver[:end] != driver_prefix or
            sha256(driver_prefix).hexdigest() != record['driver_prefix_sha256']):
        raise ValueError(f'The original source or driver differs from the archived run for {file}')
    for item in record['theorem_components']:
        start, stop = item['original_range']
        if sha256(original[start:stop]).hexdigest() != item['original_call_sha256']:
            raise ValueError(f'Different original source call at byte {start} in {file}')

    output.mkdir(parents=True)
    sandbox = output / 'outputs'
    sequents = output / 'sequents'
    sandbox.mkdir()
    sequents.mkdir()
    (output / 'original-driver-prefix.ml').write_bytes(driver_prefix)
    observer = corpus.read(prefix + 'original-tuple-observer.ml').decode()
    inventory = 'needs "miz3/miz3_source_inventory.ml";;'
    if not observer.startswith(inventory + '\n'):
        raise ValueError('The archived observer uses a different original-sequent inventory')
    module = repository / 'miz3/miz3_source_inventory.ml'
    (output / 'original-tuple-observer.ml').write_text(
        f'loadt {ml_string(module)};;' + observer.removeprefix(inventory))
    logging = record.get('original_option')
    setting = ''
    if logging:
        if (logging['file'] != 'Formal_ineqs/arith_options.hl' or
                logging['assignment'] != 'Arith_options.float_log := true;;'):
            raise ValueError('Unexpected option in the archived formal float-data run')
        setting = f"needs {ml_string(logging['file'])};;\n{logging['assignment']}\n"
    return ('use_file_raise_failure := true;;\n'
            f'Sys.chdir {ml_string(sandbox)};;\n'
            f'loadt {ml_string(output / "original-driver-prefix.ml")};;\n' + setting +
            f'loadt {ml_string(output / "original-tuple-observer.ml")};;\n'
            f'let restore = Miz3_original_tuple_observer.install {ml_string(file)} {ml_string(sequents)};;\n'
            f'let () = (try loadt {ml_string(stock / file)}; '
            f'close_out (open_out {ml_string(output / "original-loaded.ok")}) '
            f'with error -> let channel = open_out {ml_string(output / "original-load-diagnostic.txt")} in '
            'output_string channel (Printexc.to_string error ^ "\\n"); close_out channel); '
            f'restore (); print_endline "{MARKER}";;\n')


def check(corpus, prefix, record, output):
    returned = (output / 'original-loaded.ok').is_file()
    transcript = (output / 'native.log').read_bytes().splitlines()
    if returned != record['source_returned'] or not any(MARKER.encode() == line.strip().removeprefix(b'# ') for line in transcript):
        raise ValueError('The original source outcome differs from the archived run')
    if not returned:
        original_log = corpus.read(prefix + 'original.log').splitlines()
        errors = [line for line in original_log if line.startswith(b'Exception: ')]
        if not errors or errors[-1] not in transcript or not (output / 'original-load-diagnostic.txt').is_file():
            raise ValueError('The reproduced source failure differs from the archived run')
    observed = {line for line in transcript if line.startswith(b'MIZ3_TUPLE_THEOREM\t')}
    expected = set()
    for item in record['theorem_components']:
        saved = corpus.read(prefix + item['member'])
        if sha256(saved).hexdigest() != item['theorem_sequent_sha256'] or (output / item['member']).read_bytes() != saved:
            raise ValueError(f"Different complete HOL sequent at {item['original_range']}")
        start, stop = item['original_range']
        expected.add(f'MIZ3_TUPLE_THEOREM\t{start}\t{stop}\t{md5(saved).hexdigest()}'.encode())
    if observed != expected:
        raise ValueError('The reproduced theorem-call inventory differs from the archived run')
    noun = 'sequent' if len(expected) == 1 else 'sequents'
    print(f"{record['roots'][0]} matched {len(expected)} exact HOL {noun} and the original source outcome", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--stock', required=True, type=Path, help='built pinned HOL Light checkout')
    parser.add_argument('--corpus', required=True, type=Path, help='audited checked corpus ZIP')
    parser.add_argument('--file', required=True, choices=(EXAMPLES, FLOAT_DATA))
    parser.add_argument('--float-log', action='store_true', help='replay the float-data run with logging enabled')
    parser.add_argument('--out', required=True, type=Path)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--prepare-only', action='store_true', help='write the driver for an existing original HOL session')
    mode.add_argument('--verify-only', action='store_true', help='compare an existing output directory to the corpus')
    args = parser.parse_args()
    stock, output = args.stock.resolve(), args.out.resolve()
    with ZipFile(args.corpus) as corpus:
        prefix, record = archived_run(corpus, args.file, args.float_log)
        if subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=stock, text=True).strip() != record['source_commit']:
            raise ValueError('The HOL checkout has a different original revision')
        if not args.verify_only:
            driver = prepare(corpus, prefix, record, stock, output)
            (output / 'native-reproduction.ml').write_text(driver)
            if args.prepare_only:
                return
            os.environ['TMPDIR'] = str(output)
            session(stock, f'loadt {ml_string(output / "native-reproduction.ml")};;', output / 'native.log', MARKER)
        check(corpus, prefix, record, output)


if __name__ == '__main__':
    main()

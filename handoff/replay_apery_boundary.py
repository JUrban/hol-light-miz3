#!/usr/bin/env python3
"""Reproduce the original Apéry boundary crash and check its direct HOL certificate."""

import argparse
from hashlib import md5, sha256
import json
import os
from pathlib import Path
import re
import resource
import subprocess
import sys
from zipfile import ZipFile

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'miz3'))
from run_hol_miz3 import ml_string


PIN = '433477862bb90b328a593e012e09390e99b2439b'
SOURCE = 'Examples/apery.ml'
PREFIX_END = 230085
BODY_START, BODY_END = 230110, 230316
SOURCE_DIGEST = '9afba57bc93e77595aae39a3fbb5416b49882d101c1966636ae2990a86740ead'
GOAL = 'mk_imp(`1 <= p`, mk_eq(bdry_target_tm, `&0`))'
CERTIFICATE = '''let condition = `1 <= p` in
let premise = ASSUME condition in
let product_zero coefficient generator =
  let zeroed = MP generator premise in
  TRANS (AP_TERM (mk_comb(mul_tm,coefficient)) zeroed) (SPEC coefficient REAL_MUL_RZERO) in
let sum_zero left right =
  TRANS (MK_COMB (AP_TERM add_tm left,right)) (SPEC `&0` REAL_ADD_LID) in
let sum = end_itlist sum_zero (map2 product_zero cof_tms bdry_gz) in
DISCH condition (TRANS bdry_cert_eq sum)'''
NATIVE_STACK = 128 * 1024 * 1024
OCAML_STACK = 64_000_000
SUFFIX_RUN = 'runs/apery-original-suffix-native-after-boundary-certificate-strict-types/selected-original-suffix/'


def suffix_checks(corpus, selectors, original, output):
    if not selectors:
        return ''
    tool = Path(__file__).resolve().parents[1] / 'miz3/miz3_source_inventory.ml'
    lines = original.splitlines()
    rows = []
    with ZipFile(corpus) as archive:
        profile = json.loads(archive.read(SUFFIX_RUN + 'profile.json'))
        if (profile['source_commit'] != PIN or profile['roots'] != [SOURCE] or
                profile['source_compatibility']['pinned_source_sha256'] != SOURCE_DIGEST):
            raise ValueError('The archive uses a different original Apéry source')
        inventory = dict(row.split('\t',1) for row in archive.read(SUFFIX_RUN + 'inventory.tsv').decode().splitlines())
        for selector in selectors:
            matched = re.fullmatch(r'@binding:Examples/apery\.ml:([1-9][0-9]*):4:([A-Z][A-Z_0-9]*):0', selector)
            if not matched or selector not in profile['selected_target_positions']:
                raise ValueError(f'The archive does not record an exact suffix binding for {selector}')
            line, name = int(matched[1]), matched[2]
            if line > len(lines) or not re.match(rb'let ' + name.encode() + rb'\b', lines[line-1]):
                raise ValueError(f'The original source differs at {selector}')
            stem = md5(selector.encode()).hexdigest()
            sequent = archive.read(SUFFIX_RUN + 'proofs/' + stem + '.sequent')
            if md5(sequent).hexdigest() != inventory[selector]:
                raise ValueError(f'The archived original sequent differs at {selector}')
            path = output / (stem + '.sequent')
            path.write_bytes(sequent)
            rows.append(f'({ml_string(selector)}, {name}, {ml_string(path)})')
    return (f'loadt {ml_string(tool)};;\n'
            'let () = List.iter (fun (selector,thm,path) ->\n'
            '  let ic = open_in_bin path in\n'
            '  let expected = Fun.protect ~finally:(fun () -> close_in ic)\n'
            '    (fun () -> really_input_string ic (in_channel_length ic)) in\n'
            '  if Miz3_source_inventory.sequent thm <> expected then failwith ("different sequent at " ^ selector);\n'
            '  print_endline ("MIZ3_APERY_SUFFIX_CHECKED\\t" ^ selector)) [' + '; '.join(rows) + '];;\n')


def prepare(root, output, corpus=None, selectors=()):
    original = (root / SOURCE).read_bytes()
    if sha256(original).hexdigest() != SOURCE_DIGEST or original != subprocess.check_output(
            ['git', 'show', f'{PIN}:{SOURCE}'], cwd=root):
        raise ValueError(f'{SOURCE} differs from the pinned original')
    output.mkdir(parents=True, exist_ok=True)
    prefix = output / 'original-prefix.ml'
    prefix.write_bytes(original[:PREFIX_END])
    expressions = {'original': original[BODY_START:BODY_END].decode(), 'certificate': CERTIFICATE}
    for label, expression in expressions.items():
        marker = output / (label + '.checked')
        probe = output / (label + '.ml')
        probe.write_text(f'let () = let expected = {GOAL} in\n  let actual = (\n{expression}\n) in\n'
                         '  if hyp actual <> [] || not (aconv (concl actual) expected) then '
                         'failwith "Different HOL sequent";\n'
                         f'  close_out (open_out {ml_string(marker)});;\n')
    tail = output / 'original-suffix.ml'
    if original[BODY_END:BODY_END + 2] != b';;':
        raise ValueError('The original boundary expression has no toplevel delimiter')
    tail.write_bytes(original[BODY_END + 2:])
    (output / 'suffix.ml').write_text(
        f'let BDRY_TARGET_ZERO = let expected = {GOAL} in\n  let actual = (\n{CERTIFICATE}\n) in\n'
        '  if hyp actual <> [] || not (aconv (concl actual) expected) then '
        'failwith "Different HOL sequent"; actual;;\n'
        f'loadt {ml_string(tail)};;\n'
        'let () = if hyp IRRATIONAL_ZETA3 <> [] ||\n'
        '  not (aconv (concl IRRATIONAL_ZETA3) `~rational (ZETA (&3))`) then\n'
        '    failwith "Different Apéry conclusion";;\n' +
        suffix_checks(corpus, selectors, original, output) +
        f'let () = close_out (open_out {ml_string(output / "suffix.checked")});;\n')
    return prefix


def run(root, output, prefix, suffix_only):
    _, hard = resource.getrlimit(resource.RLIMIT_STACK)
    resource.setrlimit(resource.RLIMIT_STACK, (NATIVE_STACK, hard))
    env = dict(os.environ, HOLLIGHT_DIR=str(root), HOLLIGHT_USE_MODULE='0', MIZ3_BATCH='1')
    args = [str(root / 'ocaml-hol'), '-I', str(root)]
    if env.get('OCAML_TOPLEVEL_PATH'):
        args += ['-I', env['OCAML_TOPLEVEL_PATH']]
    args += ['-init', str(root / 'hol.ml')]
    results = {}
    for label in ('suffix',) if suffix_only else ('original', 'certificate'):
        marker = output / (label + '.checked')
        marker.unlink(missing_ok=True)
        commands = f'use_file_raise_failure := true;;\nGc.set {{(Gc.get ()) with Gc.stack_limit = {OCAML_STACK}}};;\n'
        commands += (f'let () = try loadt {ml_string(prefix)}; loadt {ml_string(output / (label + ".ml"))} '
                     'with error -> prerr_endline (Printexc.to_string error); Stdlib.exit 1;;\nStdlib.exit 0;;\n')
        with (output / (label + '.log')).open('wb') as log:
            process = subprocess.run(args, cwd=root, env=env, input=commands.encode(), stdout=log, stderr=subprocess.STDOUT)
        results[label] = {'exit_code': process.returncode, 'checked': marker.is_file()}
    (output / 'results.json').write_text(json.dumps(results, indent=2) + '\n')
    print(json.dumps(results, indent=2))
    return results['suffix' if suffix_only else 'certificate'] == {'exit_code': 0, 'checked': True}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--root', required=True, type=Path, help='built checkout of the pinned original HOL Light')
    parser.add_argument('--out', required=True, type=Path)
    parser.add_argument('--suffix', action='store_true', help='replay the original suffix with the checked boundary certificate')
    parser.add_argument('--corpus', type=Path, help='paired checked corpus ZIP for exact original suffix sequents')
    parser.add_argument('--selector', action='append', default=[], help='check this archived suffix sequent during the replay')
    parser.add_argument('--prepare-only', action='store_true', help='write the exact prefix and probes for a saved HOL context')
    arguments = parser.parse_args()
    if arguments.selector and not (arguments.suffix and arguments.corpus):
        parser.error('A suffix sequent check requires --suffix and --corpus')
    root, output = arguments.root.resolve(), arguments.out.resolve()
    prefix = prepare(root, output, arguments.corpus, arguments.selector)
    if not arguments.prepare_only and not run(root, output, prefix, arguments.suffix):
        raise SystemExit(1)

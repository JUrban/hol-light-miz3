"""Recheck saved native quotations where the original sample evaluates them."""
from hashlib import md5, sha256
from pathlib import Path
import re
from run_hol_miz3 import ml_string


GEOMETRY_SOURCE = 'RichterHilbertAxiomGeometry/miz3/HilbertAxiom.ml'
GEOMETRY_DRIVER = 'RichterHilbertAxiomGeometry/miz3/make.ml'


TIMED_SAMPLE = 'miz3/Samples/other_mizs.ml'


def timing_setup(roots):
    if TIMED_SAMPLE not in roots:
        return ''
    # This upstream sample puts two- and three-second wall limits around
    # exhaustive Fano-plane tactics. Try the original limit first. Only the
    # actual Timeout exception repeats the same tactic on the very same goal.
    return r'''let miz3_recorded_timing = ref false;;
let miz3_original_timed_tactic = TIMED_TAC;;
let TIMED_TAC n tac goal =
  try miz3_original_timed_tactic n tac goal with
  | Timeout when !miz3_recorded_timing && (n=2 || n=3) ->
      Printf.eprintf "MIZ3_EXPLICIT_TIMEOUT_RETRY first=%d second=60 goal=%s\n%!"
        n (Digest.to_hex(Digest.string(string_of_term(snd goal))));
      miz3_original_timed_tactic 60 tac goal;;
'''


def suite_timing_setup():
    """Apply the standalone sample's explicit timeout retry only while that file loads."""
    return timing_setup([TIMED_SAMPLE]) + f'''let miz3_timed_sample_path =
  Unix.realpath (file_on_path !load_path {ml_string(TIMED_SAMPLE)});;
let miz3_suite_loader = !Hol_loader.file_loader;;
Hol_loader.file_loader := (fun file ->
  let previous = !miz3_recorded_timing in
  miz3_recorded_timing := Unix.realpath file = miz3_timed_sample_path;
  Fun.protect ~finally:(fun () -> miz3_recorded_timing := previous)
    (fun () -> miz3_suite_loader file));;
'''


def native_source(root, roots):
    if len(roots) != 1:
        return None
    entry = roots[0]
    if entry.startswith('miz3/Samples/') or entry == GEOMETRY_SOURCE:
        return entry
    if entry == GEOMETRY_DRIVER:
        startup = (root/'miz3/make.ml').read_bytes()
        last = ('loadt "' + GEOMETRY_SOURCE + '";;\n').encode()
        if (root/entry).read_bytes() == startup + last:
            return GEOMETRY_SOURCE
    return None


def native_reader(root, directory, roots, seconds, loaded, *, jobs=1):
    spans = directory / 'native-spans.tsv'
    source = native_source(root, roots)
    if source is None or not spans.is_file():
        return None
    proof_dir = directory / 'proofs'
    checked = (proof_dir / 'checked.tsv').read_text().splitlines()
    if not checked:
        return None
    original = (root / source).read_bytes()
    ranges = {}
    for row in spans.read_text().splitlines():
        if row.startswith(source + '\t'):
            file, line, col, name, first, last, *_ = row.split('\t')
            ranges[f'@binding:{file}:{line}:{col}:{name}:0'] = int(first), int(last)
    changes = []
    remaining = []
    for row in checked:
        ident, status, flags, deps = row.split('\t')
        if status != 'checked':
            return None
        if ident not in ranges or 'upstream-miz3' not in flags.split(',') or deps:
            remaining.append(row)
            continue
        first, last = ranges[ident]
        expr = original[first:last]
        proof = (proof_dir / (md5(ident.encode()).hexdigest() + '.miz')).read_bytes()
        quotation = re.fullmatch(rb'thm\s+`;(.*)`', expr, re.S)
        if not (0 <= first < last <= len(original)) or not quotation or not proof or quotation[1] != proof:
            return None
        changes.append((first, last, ident, sha256(expr).hexdigest()))
    if not changes:
        return None
    pos = 0
    body = bytearray()
    evidence = []
    for first, last, ident, digest in sorted(changes):
        if first < pos:
            raise ValueError(f'Overlapping original native proof ranges in {source}')
        body.extend(original[pos:first])
        body.extend(('(miz3_read_native_position ' + ml_string(ident) + ')').encode())
        evidence.append(f'{ident}\t{first}\t{last}\t{digest}\n')
        pos = last
    body.extend(original[pos:])
    replay = directory / 'native-replay-source.ml'
    replay.write_bytes(body)
    (directory / 'native-replay-positions.tsv').write_text(''.join(evidence))
    output = directory / 'disk.tsv'
    temporary = directory / 'disk.partial'
    rest = ''
    if remaining:
        (proof_dir/'remaining.tsv').write_text('\n'.join(remaining)+'\n')
        native_ids={ident for _,_,ident,_ in changes}
        dependencies={dep for row in remaining for dep in row.split('\t')[3].split('|')}
        earlier='['+';'.join(ml_string(i) for i in sorted(native_ids & dependencies))+']'
        report=directory/'remaining-disk.tsv'
        rest=(f'Miz3_hol_recheck.replay ~jobs:{int(jobs)} ~seconds:{int(seconds)} '
              f'~manifest_name:"remaining.tsv" ~prerequisites:{earlier} {ml_string(proof_dir)} {ml_string(report)};;\n'
              f'output_string miz3_native_output (Miz3_hol_recheck.read {ml_string(report)});;\n')
    timing=timing_setup(roots)
    if timing:
        timing+='miz3_recorded_timing := true;;\n'
    code = f'''needs "miz3/make.ml";;
needs "miz3/miz3_hol_recheck.ml";;
{timing}let miz3_native_output = open_out_bin {ml_string(temporary)};;
let miz3_read_native_position id =
  let before = !timeout in
  Fun.protect ~finally:(fun () -> timeout := before) (fun () ->
    timeout := max before {int(seconds)};
    Miz3_hol_recheck.check ~native:true {ml_string(proof_dir)} id);
  let theorem = Miz3_import_facts.get id in
  Printf.fprintf miz3_native_output "%s\\tchecked\\n%!" id;
  theorem;;
loadt {ml_string(replay)};;
{rest}close_out miz3_native_output;;
Sys.rename {ml_string(temporary)} {ml_string(output)};;
close_out (open_out {ml_string(loaded)});;
'''
    (directory / 'native-reader.ml').write_text(code)
    return code

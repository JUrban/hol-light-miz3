"""Recheck saved native quotations where the original sample evaluates them."""
from hashlib import md5, sha256
from pathlib import Path
import re
from run_hol_miz3 import ml_string


GEOMETRY_SOURCE = 'RichterHilbertAxiomGeometry/miz3/HilbertAxiom.ml'
GEOMETRY_DRIVER = 'RichterHilbertAxiomGeometry/miz3/make.ml'
NATIVE_SUITE = ["miz3/make.ml", "miz3/test.ml", "miz3/test.ml"]


TIMED_SAMPLE = 'miz3/Samples/other_mizs.ml'
TIMED_SAMPLES = {TIMED_SAMPLE: [2,3], 'miz3/Samples/robbins.ml': [1,2]}


def ml_limits(seconds):
    return '['+';'.join(map(str,seconds))+']'


def timing_setup(roots):
    budgets=roots if isinstance(roots,dict) else {f:TIMED_SAMPLES[f] for f in roots if f in TIMED_SAMPLES}
    limits=sorted({n for ns in budgets.values() for n in ns})
    if not limits:
        return ''
    file=next(iter(budgets)) if len(budgets)==1 else ''
    return (f'let miz3_recorded_limits = ref {ml_limits(limits)};;\n'
            f'let miz3_timed_source = ref {ml_string(file)};;\n') + r'''let miz3_recorded_timing = ref false;;
let miz3_prior_timeout_retry = !miz3_timeout_retry;;
miz3_timeout_retry := (fun n goal ->
  if !miz3_recorded_timing && List.mem n !miz3_recorded_limits then begin
    Printf.eprintf "\nMIZ3_EXPLICIT_TIMEOUT_RETRY file=%s first=%d second=60 goal=%s\n%!"
      !miz3_timed_source n (Digest.to_hex(Digest.string(string_of_term(snd goal))));
    Some 60
  end else miz3_prior_timeout_retry n goal);;
'''


def suite_budgets(root):
    # Robbins restores the one-second default, which later files inherit
    # through the suite's second visit. Honor that first attempt everywhere.
    files=re.findall(r'^loadt "(miz3/Samples/[^"/]+\.ml)";;', (root/'miz3/test.ml').read_text(), re.M)
    return {f:sorted({1,*TIMED_SAMPLES.get(f,[])}) for f in files}


def suite_timing_setup(root):
    """Scope each original sample's timeout retry to its own loader call."""
    budgets=suite_budgets(root)
    paths=';'.join(f'(Unix.realpath (file_on_path !load_path {ml_string(f)}),({ml_string(f)},{ml_limits(ns)}))'
                   for f,ns in budgets.items())
    return timing_setup(budgets) + f'''let miz3_timed_sample_paths = [{paths}];;
let miz3_suite_loader = !Hol_loader.file_loader;;
Hol_loader.file_loader := (fun file ->
  let active = !miz3_recorded_timing and limits = !miz3_recorded_limits and source = !miz3_timed_source in
  let name,allowed = Option.value (List.assoc_opt (Unix.realpath file) miz3_timed_sample_paths) ~default:("",[]) in
  miz3_timed_source := name;
  miz3_recorded_limits := allowed;
  miz3_recorded_timing := !miz3_recorded_limits <> [];
  Fun.protect ~finally:(fun () -> miz3_recorded_timing := active; miz3_recorded_limits := limits; miz3_timed_source := source)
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
    if not spans.is_file():
        return None
    if roots == NATIVE_SUITE:
        sources = re.findall(r'^loadt "(miz3/Samples/[^"/]+\.ml)";;', (root/roots[1]).read_text(), re.M)
    else:
        sources = [source] if source else []
    if not sources:
        return None
    proof_dir = directory / 'proofs'
    checked = (proof_dir / 'checked.tsv').read_text().splitlines()
    originals = {f:(root/f).read_bytes() for f in sources}
    ranges = {}
    for row in spans.read_text().splitlines():
        if row.split('\t',1)[0] in originals:
            file, line, col, name, first, last, *_ = row.split('\t')
            ranges[f'@binding:{file}:{line}:{col}:{name}'] = file, int(first), int(last)
    visits = 2 if roots == NATIVE_SUITE else 1
    changes = {(f,n):[] for f in sources for n in range(visits)}
    remaining = []
    for row in checked:
        ident, status, flags, deps = row.split('\t')
        if status != 'checked':
            return None
        position, _, occurrence = ident.rpartition(':')
        if not occurrence.isdecimal() or int(occurrence)>=visits or position not in ranges or 'upstream-miz3' not in flags.split(',') or deps:
            remaining.append(row)
            continue
        file, first, last = ranges[position]
        original = originals[file]
        expr = original[first:last]
        proof = (proof_dir / (md5(ident.encode()).hexdigest() + '.miz')).read_bytes()
        quotation = re.fullmatch(rb'thm\s+`;(.*)`', expr, re.S)
        if not (0 <= first < last <= len(original)) or not quotation or not proof or quotation[1] != proof:
            return None
        changes[file,int(occurrence)].append((first, last, ident, sha256(expr).hexdigest()))
    if not any(changes.values()):
        return None
    evidence = []
    copies = {}
    native_ids = set()
    for (file, visit), edits in changes.items():
        if not edits:
            continue
        original = originals[file]
        pos = 0
        body = bytearray()
        for first, last, ident, digest in sorted(edits):
            if first < pos:
                raise ValueError(f'Overlapping original native proof ranges in {file}')
            body.extend(original[pos:first])
            body.extend(('(miz3_read_native_position ' + ml_string(ident) + ')').encode())
            evidence.append(f'{ident}\t{first}\t{last}\t{digest}\n')
            native_ids.add(ident)
            pos = last
        body.extend(original[pos:])
        replay = directory / ('native-replay-source.ml' if source else f'native-replay-{visit}-'+Path(file).name)
        replay.write_bytes(body)
        copies[file,visit] = replay
    (directory / 'native-replay-positions.tsv').write_text(''.join(evidence))
    output = directory / 'disk.tsv'
    temporary = directory / 'disk.partial'
    rest = ''
    if remaining:
        (proof_dir/'remaining.tsv').write_text('\n'.join(remaining)+'\n')
        dependencies={dep for row in remaining for dep in row.split('\t')[3].split('|')}
        earlier='['+';'.join(ml_string(i) for i in sorted(native_ids & dependencies))+']'
        report=directory/'remaining-disk.tsv'
        rest=(f'Miz3_hol_recheck.replay ~jobs:{int(jobs)} ~seconds:{int(seconds)} '
              f'~manifest_name:"remaining.tsv" ~prerequisites:{earlier} {ml_string(proof_dir)} {ml_string(report)};;\n'
              f'output_string miz3_native_output (Miz3_hol_recheck.read {ml_string(report)});;\n')
    if roots == NATIVE_SUITE:
        routes=[]
        for f in sources:
            per_visit=['Some '+ml_string(copies[f,n]) if (f,n) in copies else 'None' for n in range(visits)]
            if any((f,n) in copies for n in range(visits)):
                routes.append(f'(Unix.realpath (file_on_path !load_path {ml_string(f)}),ref ['+';'.join(per_visit)+'])')
        routing=';'.join(routes)
        # The outer timeout hook sees the original filename before the inner
        # loader substitutes that file's byte-checked proof expressions.
        timing=(f'timeout := {int(seconds)};;\nlet miz3_replay_paths = [{routing}];;\n'
                'let miz3_original_loader = !Hol_loader.file_loader;;\n'
                'Hol_loader.file_loader := (fun file -> match List.assoc_opt (Unix.realpath file) miz3_replay_paths with\n'
                ' | Some remaining -> (match !remaining with\n'
                '   | entry::rest -> remaining:=rest; miz3_original_loader (Option.value entry ~default:file)\n'
                '   | [] -> failwith ("Unexpected extra source visit: "^file))\n'
                ' | None -> miz3_original_loader file);;\n'
                +suite_timing_setup(root))
        execute=('loadt "miz3/test.ml";;\n' * visits + 'Hol_loader.file_loader := miz3_original_loader;;\n'
                 +'List.iter (fun (file,rest) -> if !rest<>[] then failwith ("Missing source visit: "^file)) miz3_replay_paths;;')
    else:
        timing=timing_setup(roots)
        if timing:
            timing+='miz3_recorded_timing := true;;\n'
        execute=f'loadt {ml_string(copies[source,0])};;'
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
{execute}
{rest}close_out miz3_native_output;;
Sys.rename {ml_string(temporary)} {ml_string(output)};;
close_out (open_out {ml_string(loaded)});;
'''
    (directory / 'native-reader.ml').write_text(code)
    return code

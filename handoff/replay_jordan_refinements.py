#!/usr/bin/env python3
"""Replay the original Jordan driver prefix and a saved batch of refinements."""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
from types import SimpleNamespace
from zipfile import ZipFile

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'miz3'))
import hol_miz3_worker
from miz3_dmtcp import DmtcpHOL
from run_hol_miz3 import ml_string
import run_hol_miz3_corpus as corpus


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for argument in ('root', 'archive', 'modules', 'prefix', 'out'):
        parser.add_argument('--' + argument, type=Path, required=True)
    parser.add_argument('--selector', action='append', default=[], help='replay one original binding, repeatable')
    parser.add_argument('--seconds', type=int, default=75)
    parser.add_argument('--plan', action='store_true', help='verify the archived inputs and print the replay context')
    options = parser.parse_args()
    if options.seconds < 1:
        parser.error('Supply a positive proof time limit')
    root = options.root.resolve()
    prefix_path = options.prefix.resolve()
    if not options.plan and not os.environ.get('MIZ3_DMTCP_CACHE'):
        parser.error('Set MIZ3_DMTCP_CACHE to the persistent stage directory')
    with ZipFile(options.archive) as source:
        profile = json.loads(source.read('profile.json'))
        prefix = source.read('source-prefix.ml')
        inventory = dict(line.split(b'\t', 1) for line in source.read('inventory.tsv').splitlines())
        checked = {line.removesuffix(b'\tchecked') for line in source.read('disk.tsv').splitlines()
                   if line.endswith(b'\tchecked')}
        manifest = source.read('toolchain-runtime.tsv')
        if ('reader-toolchain-runtime.tsv' in source.NameToInfo and
                source.read('reader-toolchain-runtime.tsv') != manifest):
            raise ValueError('The archive uses different producer and reader runtimes')
        hashes = dict(line.split('\t', 1) for line in manifest.decode().splitlines())
    driver = 'Jordan/make.ml'
    entry = 'Jordan/jordan_curve_theorem.ml'
    references = profile.get('preloaded_source_references', [])
    if (profile['original_driver'] != driver or profile['next_original_source'] != entry
            or profile.get('roots') != [entry] or not profile.get('ordinary_shared_parent')
            or references not in ([], ['labels_flag', 'EVERY_STEP_TAC'])):
        raise ValueError('This archive does not record the Jordan refinement driver')
    attempted = profile.get('selected_target_positions', [])
    selected = list(dict.fromkeys(options.selector)) if options.selector else attempted
    if not selected:
        parser.error('Supply --selector for a whole-article archive')
    for selector in selected:
        if not selector.startswith('@binding:' + entry + ':') or selector.encode() not in inventory:
            raise ValueError(f'The archive has no original sequent for {selector}')
        if attempted and selector not in attempted:
            raise ValueError(f'The archive did not attempt {selector}')
    if options.selector:
        checked.intersection_update(selector.encode() for selector in selected)
    for name in (driver, entry):
        original = subprocess.check_output(['git', 'show', profile['source_commit'] + ':' + name], cwd=root)
        if original != (root / name).read_bytes():
            raise ValueError(f'The checkout differs from the original {name}')
    driver_bytes = (root / driver).read_bytes()
    if (driver_bytes != prefix + f'loadt "{entry}";;\n'.encode()
            or sha256(prefix).hexdigest() != profile['original_driver_prefix_sha256']
            or sha256(driver_bytes).hexdigest() != profile['original_driver_sha256']):
        raise ValueError('The retained prefix differs from the original driver')
    if prefix_path.exists() and prefix_path.read_bytes() != prefix:
        raise ValueError(f'The stored driver prefix already has different bytes at {prefix_path}')
    modules = {}
    for module, digest in hashes.items():
        if Path(module).name != module or len(digest) != 64 or any(c not in '0123456789abcdef' for c in digest):
            raise ValueError(f'Invalid archived runtime module {module}')
        data = (options.modules / (digest + '.ml')).read_bytes()
        if sha256(data).hexdigest() != digest:
            raise ValueError(f'A saved runtime module has different bytes for {module}')
        modules[module] = data
    if options.plan:
        print(json.dumps(dict(driver=driver, driver_prefix_sha256=sha256(prefix).hexdigest(),
                              source_commit=profile['source_commit'], references=references,
                              original_sequents={s: inventory[s.encode()].decode() for s in selected}), indent=2))
        return
    prefix_path.parent.mkdir(parents=True, exist_ok=True)
    if not prefix_path.exists():
        prefix_path.write_bytes(prefix)

    class JordanPrefix(DmtcpHOL):
        def __init__(self, checkout, cache, needs, prefixes, preparation):
            if checkout != root or needs or prefixes or preparation:
                raise ValueError('The Jordan driver prefix requires its original article context')
            super().__init__(checkout, cache, ['Jordan/metric_spaces.ml'], (),
                             f'loadt {ml_string(prefix_path)};;\n')

    class JordanWorker(hol_miz3_worker.WarmHOL):
        def start(self, directory, source, tag):
            if tag == 'original':
                install = 'Miz3_binding_log.install !hol_dir;;\n'
                if self.dmtcp is None or source.count(install) != 1:
                    raise ValueError('The proof producer needs the restored ordinary Jordan prefix')
                tracking = ''.join(f'Miz3_binding_log.track_source_reference "@binding:Jordan/" {name};;\n'
                                   for name in references)
                source = source.replace(install, install + tracking)
            return super().start(directory, source, tag)

    hol_miz3_worker.DmtcpHOL = JordanPrefix
    corpus.WarmHOL = JordanWorker
    corpus.runtime_snapshot = lambda _: modules.copy()
    corpus.run(SimpleNamespace(root=root, out=options.out.resolve(), profile=['source/' + entry],
                              plan_only=False, seed=[], entry_bindings_only=True, ordinary_shared_parent=True,
                              profiles_at_once=1, jobs=1, seconds=options.seconds, load_seconds=7200,
                              binding=selected))
    archive, = (options.out / 'archives').glob('*.zip')
    with ZipFile(archive) as replay:
        observed = dict(line.split(b'\t', 1) for line in replay.read('inventory.tsv').splitlines())
        outcomes = dict(line.split(b'\t', 1) for line in replay.read('disk.tsv').splitlines())
        if options.selector:
            for line in replay.read('proofs/results.tsv').decode().splitlines():
                selector, status, detail, _ = line.split('\t', 3)
                if selector in selected:
                    result = outcomes.get(selector.encode(), status.encode()).decode()
                    print(f'{selector}\t{result}\t{detail}')
    for binding in selected:
        selector = binding.encode()
        if observed.get(selector) != inventory[selector]:
            raise ValueError(f'The original sequent changed for {binding}')
    if any(outcomes.get(selector) != b'checked' for selector in checked):
        raise ValueError('The replay did not independently check every previously checked proof')
    print(f'Matched {len(selected)} original sequents and reproduced {len(checked)} independent checks')


if __name__ == '__main__':
    main()

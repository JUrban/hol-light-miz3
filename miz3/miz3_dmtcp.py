"""Persist an ordinary HOL Light dependency load with DMTCP."""

import fcntl
from hashlib import sha256
import json
import os
from pathlib import Path
import platform
import shutil
import signal
import subprocess
import tempfile
import time

from run_hol_miz3 import ml_string


ENVIRONMENT = ('PATH', 'HOME', 'LANG', 'LC_ALL', 'OCAMLPATH', 'OCAML_TOPLEVEL_PATH',
               'CAML_LD_LIBRARY_PATH', 'LD_LIBRARY_PATH', 'HOLLIGHT_LOAD_PATH')
STARTUP_MODULES = ('miz3_shared_context.ml', 'miz3_source_expression.ml')


def await_file(path, process, timeout=None):
    started = time.monotonic()
    while not path.is_file():
        if process.poll() is not None:
            raise RuntimeError(f'HOL exited with status {process.returncode} before writing {path}')
        if timeout is not None and time.monotonic() - started > timeout:
            raise RuntimeError(f'HOL did not write {path} within {timeout} seconds')
        time.sleep(0.1)


def send_file(request, source):
    temporary = request.with_suffix('.partial')
    temporary.write_text(source + '\n')
    temporary.replace(request)


def request_loop(directory, resumed):
    """Move a restored HOL dispatcher to a different request directory."""
    request = ml_string(directory / 'request.ml')
    active = ml_string(directory / 'active.ml')
    return (f'let () = Stdlib.close_out (Stdlib.open_out {ml_string(resumed)}); '
            'try while true do '
            f'if Sys.file_exists {request} then (Sys.rename {request} {active}; '
            f'try loadt {active} with ex -> Stdlib.prerr_endline (Printexc.to_string ex)) '
            'else Unix.sleepf 0.1 done with ex -> '
            'Stdlib.prerr_endline (Printexc.to_string ex); Stdlib.exit 1;;')


def original_identity(root, needs, environment, launch, preparation, startup_snapshot=None):
    revision = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=root).decode().strip()
    status = subprocess.check_output(['git', 'diff', '--name-only', '-z', 'HEAD'], cwd=root)
    modified = {}
    for path in os.fsdecode(status).split('\0'):
        if path and not path.startswith('miz3/'):
            source = root / path
            modified[path] = sha256(source.read_bytes()).hexdigest() if source.is_file() else None
    startup = [sha256(path.read_bytes()).hexdigest()
               for path in (root / 'ocaml-hol', root / 'pa_j.cmo', launch)]
    for module in STARTUP_MODULES:
        path = root / 'miz3' / module
        if startup_snapshot is not None and (startup_snapshot / module).is_file():
            path = startup_snapshot / module
        startup.append(sha256(path.read_bytes()).hexdigest())
    return dict(root=str(root), revision=revision, needs=list(needs), modified=modified,
                environment=environment, abi=[platform.machine(), *platform.libc_ver()],
                startup=startup, preparation=preparation)


class DmtcpHOL:
    def __init__(self, root, cache, needs, prefixes, preparation):
        launch = shutil.which('dmtcp_launch')
        if launch is None:
            raise RuntimeError('dmtcp_launch is unavailable on PATH')
        self.bin = Path(launch).resolve().parent
        environment = {name: os.environ[name] for name in ENVIRONMENT if name in os.environ}
        # Miz3 uses SIGUSR2 for its own interrupt handler.
        environment['DMTCP_SIGCKPT'] = str(signal.SIGRTMIN + 5)
        startup_snapshot = os.getenv('MIZ3_DMTCP_STARTUP_DIR') or None
        if startup_snapshot:
            startup_snapshot = Path(startup_snapshot).resolve()
            if not any((startup_snapshot / module).is_file() for module in STARTUP_MODULES):
                raise RuntimeError(f'No saved DMTCP startup modules at {startup_snapshot}')
        identity = original_identity(root, needs, environment, self.bin / 'dmtcp_launch', preparation,
                                     startup_snapshot=startup_snapshot)
        tracked = None
        if '@DMTCP_TRACKED@' in preparation:
            tracked = subprocess.check_output(['git', 'ls-files', '*.ml', '*.hl'], cwd=root)
            identity['tracked_sources_sha256'] = sha256(tracked).hexdigest()
        # A change in the checkpoint bootstrap also invalidates older images.
        identity['bootstrap_version'] = 1
        key = sha256(json.dumps(identity, sort_keys=True).encode()).hexdigest()[:20]
        stage = Path(needs[-1]).stem if needs else 'core'
        self.context = cache / f'{stage}-{key}'
        record = self.context / 'checkpoint.json'
        reuse_only = bool(startup_snapshot) or os.environ.get('MIZ3_DMTCP_REUSE_ONLY') == '1'
        rebuild = os.environ.get('MIZ3_DMTCP_REBUILD') == '1'
        if reuse_only and rebuild:
            raise RuntimeError('MIZ3_DMTCP_REBUILD conflicts with reuse-only checkpoint selection')
        if reuse_only and not record.is_file():
            raise RuntimeError(f'No compatible saved DMTCP checkpoint at {record}')
        self.context.mkdir(mode=0o700, parents=True, exist_ok=True)
        self.lock = (self.context / 'context.lock').open('a')
        fcntl.flock(self.lock, fcntl.LOCK_EX)
        self.process = None
        self.log = None
        self.request = self.context / 'request.ml'
        self.env = dict(environment, DMTCP_TMPDIR=str(self.context / 'tmp'),
                        TMPDIR=str(self.context / 'scratch'), HOLLIGHT_DIR=str(root),
                        HOLLIGHT_USE_MODULE='0', MIZ3_BATCH='1')
        for name in ('tmp', 'scratch'):
            (self.context / name).mkdir(mode=0o700, exist_ok=True)
        try:
            if not record.is_file() or rebuild:
                if reuse_only:
                    raise RuntimeError(f'No compatible saved DMTCP checkpoint at {record}')
                if tracked is not None:
                    inventory = self.context / 'tracked-sources.txt'
                    inventory.write_bytes(tracked)
                    preparation = preparation.replace('@DMTCP_TRACKED@', ml_string(inventory))
                self.capture(root, preparation, record, identity)
            metadata = json.loads(record.read_text())
            if metadata['identity'] != identity:
                raise RuntimeError(f'Checkpoint identity differs in {record}')
            loaded = (self.context / 'loaded-files.txt').read_text().splitlines()
            if {Path(path).name for path in prefixes} & set(loaded):
                raise RuntimeError('A source prefix changes a file in the saved dependency context')
            image = self.context / metadata['image']
            if not image.is_file() or image.stat().st_size != metadata['bytes']:
                self.retire(record)
                raise RuntimeError(f'Incomplete DMTCP image {image}')
            self.request.unlink(missing_ok=True)
            # The saved dispatcher polls a fixed path inside the image. Move
            # it to a private request loop before releasing the image lock.
            run = Path(tempfile.mkdtemp(prefix='restart-', dir=self.context))
            resumed = run / 'resumed'
            request = run / 'request.ml'
            (run / 'tmp').mkdir()
            self.log = (run / 'restart.log').open('wb')
            started = time.monotonic()
            self.process = subprocess.Popen(
                [self.bin / 'dmtcp_restart', '--new-coordinator', '--coord-port', '0', image],
                cwd=root, env=dict(self.env, DMTCP_TMPDIR=str(run / 'tmp')), stdin=subprocess.DEVNULL, stdout=self.log,
                stderr=subprocess.STDOUT)
            try:
                self.send(request_loop(run, resumed))
                await_file(resumed, self.process, timeout=180)
            except (OSError, RuntimeError):
                self.retire(record)
                raise
            self.request = request
            self.lock.close()
            print(f'Restarted HOL from {image} in {time.monotonic() - started:.2f} seconds', flush=True)
        except BaseException:
            if self.process is not None and self.process.poll() is None:
                self.process.kill()
                self.process.wait()
            self.close()
            raise

    def retire(self, record):
        record.replace(self.context / f'checkpoint-failed-{time.time_ns()}.json')

    def capture(self, root, preparation, record, identity):
        # The checkpoint holds the ordinary HOL context. Load the current
        # importer in the restarted process so printer edits can reuse it.
        ready = self.context / 'ready'
        ready.unlink(missing_ok=True)
        self.request.unlink(missing_ok=True)
        queued = ml_string(self.request)
        active = ml_string(self.context / 'active.ml')
        inventory = ml_string(self.context / 'loaded-files.txt')
        prepare = self.context / 'prepare.ml'
        prepare.write_text(preparation.replace('@DMTCP_RECEIPT@', ml_string(self.context / 'shared-load.tsv')))
        setup = self.context / 'bootstrap.ml'
        setup.write_text(
            'use_file_raise_failure := true;;\n#load "unix.cma";;\n'
            f'let () = try loadt {ml_string(prepare)} with ex -> '
            'prerr_endline (Printexc.to_string ex); Stdlib.exit 1;;\n'
            f'let () = let channel = open_out {inventory} in '
            'List.iter (fun (name,_) -> output_string channel (name ^ "\\n")) !loaded_files; '
            f'close_out channel; close_out (open_out {ml_string(ready)});\n'
            'while true do '
            f'if Sys.file_exists {queued} then (Sys.rename {queued} {active}; '
            f'try loadt {active} with ex -> prerr_endline (Printexc.to_string ex)) '
            'else Unix.sleepf 0.1 done;;\n')
        port = self.context / 'coordinator.port'
        args = [self.bin / 'dmtcp_launch', '--new-coordinator', '--coord-port', '0',
                '--port-file', port, '--ckptdir', self.context, '--no-gzip', root / 'ocaml-hol', '-I', root]
        if toplevel := self.env.get('OCAML_TOPLEVEL_PATH'):
            args.extend(('-I', toplevel))
        args.extend(('-init', root / 'hol.ml'))
        started = time.monotonic()
        with setup.open('rb') as commands, (self.context / 'capture.log').open('wb') as log:
            with subprocess.Popen(args, cwd=root, env=self.env, stdin=commands, stdout=log,
                                  stderr=subprocess.STDOUT) as process:
                try:
                    await_file(ready, process)
                    loaded = time.monotonic()
                    existing = set(self.context.glob('*.dmtcp'))
                    subprocess.run([self.bin / 'dmtcp_command', '--coord-port', port.read_text().strip(),
                                    '--bcheckpoint'], env=self.env, check=True, timeout=300)
                    # The coordinator can acknowledge before the process has
                    # renamed the completed image into place.
                    while not (images := set(self.context.glob('*.dmtcp')) - existing):
                        if process.poll() is not None or time.monotonic() - loaded > 300:
                            raise RuntimeError(f'DMTCP did not finish writing an image in {self.context}')
                        time.sleep(0.1)
                    image, = images
                    temporary = record.with_suffix('.partial')
                    temporary.write_text(json.dumps(dict(identity=identity, image=image.name,
                        bytes=image.stat().st_size, load_seconds=loaded - started,
                        save_seconds=time.monotonic() - loaded), indent=2) + '\n')
                    temporary.replace(record)
                finally:
                    if process.poll() is None:
                        send_file(self.request, 'Stdlib.exit 0;;')
                        try:
                            process.wait(timeout=30)
                        except subprocess.TimeoutExpired:
                            process.kill()
                            process.wait()
                    self.request.unlink(missing_ok=True)

    def send(self, command):
        while self.request.exists():
            if self.process.poll() is not None:
                raise BrokenPipeError('DMTCP HOL exited before reading the previous command')
            time.sleep(0.1)
        if self.process.poll() is not None:
            raise BrokenPipeError('DMTCP HOL has exited')
        send_file(self.request, command)

    def close(self):
        self.request.unlink(missing_ok=True)
        if self.log is not None:
            self.log.close()
        self.lock.close()

"""Fork isolated jobs from a stock or observed HOL Light core."""
import json
import os
import signal
from pathlib import Path
import subprocess
import sys
import tempfile
import time
from threading import Lock

from miz3_dmtcp import DmtcpHOL, STARTUP_MODULES
from run_hol_miz3 import ml_string, runtime_snapshot, stage_checkout, stage_prefixes, stage_runtime


def oom_kills():
    try:
        counters = dict(line.split() for line in Path("/sys/fs/cgroup/memory.events").read_text().splitlines())
        return int(counters["oom_kill"])
    except (OSError, KeyError, ValueError):
        return None


class WarmHOL:
    def __init__(self, root, work, observed, *, preparation="", runtime=None, core_files=(), local_sites=(), prefixes=None,
                 shared_needs=(), checkpoint_preparation=None):
        self.write_lock = Lock()
        self.temp = tempfile.TemporaryDirectory(prefix="native-miz3-")
        self.base = Path(self.temp.name)
        self.root = self.base / "hol"
        self.root.mkdir()
        stage_checkout(root,self.root,runtime if runtime is not None else runtime_snapshot(root),
                       observed=observed,core_files=core_files,local_sites=local_sites)
        if prefixes:
            stage_prefixes(self.root,prefixes)
        env = dict(os.environ, HOLLIGHT_DIR=str(self.root), HOLLIGHT_USE_MODULE="0", MIZ3_BATCH="1")
        self.solver_scratch = bool(env.get("TMPDIR"))
        if self.solver_scratch:
            scratch = self.base / "solver-files"
            scratch.mkdir()
            preparation = 'temp_path := ' + ml_string(scratch) + ';;\n' + preparation
        args = [str(root/"ocaml-hol"), "-I", str(self.root)]
        if env.get("OCAML_TOPLEVEL_PATH"):
            args += ["-I", env["OCAML_TOPLEVEL_PATH"]]
        args += ["-init", str(self.root/"hol.ml")]
        self.dmtcp = None
        cache = os.getenv('MIZ3_DMTCP_CACHE')
        startup_snapshot = os.getenv('MIZ3_DMTCP_STARTUP_DIR')
        reuse_only = bool(startup_snapshot) or os.getenv('MIZ3_DMTCP_REUSE_ONLY') == '1'
        if reuse_only and checkpoint_preparation is not None and not observed and not cache:
            self.temp.cleanup()
            setting = 'MIZ3_DMTCP_STARTUP_DIR' if startup_snapshot else 'MIZ3_DMTCP_REUSE_ONLY'
            raise RuntimeError(f'{setting} requires MIZ3_DMTCP_CACHE')
        if cache and checkpoint_preparation is not None and not observed:
            try:
                for module in STARTUP_MODULES:
                    if startup_snapshot and (Path(startup_snapshot) / module).is_file():
                        continue
                    if (root/'miz3'/module).read_bytes() != (self.root/'miz3'/module).read_bytes():
                        raise RuntimeError(f'The staged {module} differs from the original warm loader')
                self.dmtcp = DmtcpHOL(root, Path(cache).resolve(), shared_needs, prefixes or (), checkpoint_preparation)
            except (OSError, RuntimeError, subprocess.SubprocessError, ValueError) as error:
                if reuse_only:
                    self.temp.cleanup()
                    raise
                print(f'DMTCP context unavailable, loading HOL normally ({error})', file=sys.stderr, flush=True)
        if self.dmtcp is None:
            self.log = (work/("observer.log" if observed else "reader.log")).open("wb")
            self.process = subprocess.Popen(args, stdin=subprocess.PIPE, stdout=self.log, stderr=subprocess.STDOUT,
                                            cwd=self.root, env=env, text=True)
        else:
            self.log = self.dmtcp.log
            self.process = self.dmtcp.process
            print(f'Restored DMTCP context {self.dmtcp.context}', flush=True)
        self.ready = self.base/"ready"
        self.failed = self.base/"failed"
        setup = self.base/"prepare.ml"
        restored_tools = ''
        if self.dmtcp is not None:
            scanner = ml_string(self.root / 'miz3/miz3_source_expression.ml')
            # The observer uses the staged scanner's AST types. An earlier
            # checkpoint may already have loaded an incompatible version.
            restored_tools = (
                'let () = match Stdlib.List.assoc_opt "miz3_source_expression.ml" !loaded_files with\n'
                f'  | Some digest when digest <> Digest.file {scanner} -> loadt {scanner}\n'
                '  | _ -> ();;\n')
        setup.write_text(restored_tools+'loadt "miz3/miz3_warm_worker.ml";;\n'+preparation)
        relocate = '' if self.dmtcp is None else (
            f'Unix.chdir {ml_string(self.root)};;\nhol_dir := {ml_string(self.root)};;\n'
            f'Unix.putenv "HOLLIGHT_DIR" {ml_string(self.root)};;\n')
        self.send(relocate+'use_file_raise_failure := true;;\nlet () = try loadt '+ml_string(setup)+
                  '; close_out (open_out '+ml_string(self.ready)+') with ex -> prerr_endline (Printexc.to_string ex); close_out (open_out '+ml_string(self.failed)+');;')
        self.send('Sys.set_signal Sys.sigchld Sys.Signal_ignore;;')

    def send(self, command):
        with self.write_lock:
            if self.dmtcp is not None:
                self.dmtcp.send(command)
            else:
                self.process.stdin.write(command+"\n")
                self.process.stdin.flush()

    def start(self, directory, source, tag):
        while not self.ready.exists():
            if self.failed.exists() or self.process.poll() is not None:
                raise RuntimeError(f"HOL core initialization failed. See {self.log.name}")
            time.sleep(.25)
        # The completion file is written only if the entire job loads without
        # an error. Reap workers in the HOL parent (SIGCHLD is reset in child).
        script = directory/(tag+".ml")
        marker = directory/(tag+".ok")
        pidfile = directory/(tag+".pid")
        launch_pid = pidfile if self.dmtcp is None else directory/(tag+".virtual.pid")
        for file in {marker, pidfile, launch_pid, marker.with_suffix('.exit.json')}:
            file.unlink(missing_ok=True)
        if self.dmtcp is not None:
            # The normal launcher reports a virtual PID under DMTCP. The
            # external supervisor needs the Linux PID and process group.
            source = ('let () = let channel = Stdlib.open_in "/proc/self/stat" in '
                      'let stat = Stdlib.input_line channel in Stdlib.close_in channel; '
                      f'let channel = Stdlib.open_out {ml_string(pidfile)} in '
                      'Stdlib.output_string channel (String.sub stat 0 (String.index stat \' \')); '
                      'Stdlib.close_out channel;;\n' + source)
        if self.solver_scratch:
            scratch = directory.resolve() / (tag + '-solver-files')
            scratch.mkdir(exist_ok=True)
            source = 'temp_path := ' + ml_string(scratch) + ';;\n' + source
        script.write_text('Sys.set_signal Sys.sigchld Sys.Signal_default;;\n'+source+
                          '\nlet () = close_out (open_out '+ml_string(marker)+');;\n')
        try:
            self.send(f'miz3_launch {ml_string(script)} {ml_string(directory/(tag+".log"))} {ml_string(launch_pid)};;')
        except BrokenPipeError:
            # Keep completed production when its ordinary parent disappears
            # before it can accept the independently scheduled reader.
            report = dict(pid=self.process.pid, state="HOL parent pipe closed before fork receipt",
                          exit_code=self.process.poll(), oom_kills_at_dispatch=oom_kills())
            marker.with_suffix('.exit.json').write_text(json.dumps(report, sort_keys=True)+'\n')
        return marker,pidfile

    def wait(self, job, *, loading=None, load_seconds=None):
        marker, pidfile = job
        start=time.monotonic()
        initial_oom = oom_kills()

        def interrupted(pid, process_status, exit_code=None):
            if marker.is_file():
                return True
            report = dict(pid=pid, state=process_status, exit_code=exit_code,
                          elapsed_seconds=round(time.monotonic()-start, 3),
                          oom_kills_at_wait_start=initial_oom, oom_kills_at_exit=oom_kills())
            if loading is not None:
                report['source_loaded'] = loading.is_file()
            marker.with_suffix('.exit.json').write_text(json.dumps(report, sort_keys=True)+'\n')
            return False

        while not marker.is_file():
            if pidfile.exists() and (pid := pidfile.read_text().strip()):
                process=Path("/proc",pid,"stat")
                try: fields=process.read_text().rsplit(")",1)[1].split()
                except FileNotFoundError:
                    return interrupted(int(pid), "child no longer present")
                if fields[0]=="Z":
                    # Linux /proc/pid/stat field 52 holds the wait status while
                    # a child is still a zombie. A reaped child's cause is unknown.
                    code=os.waitstatus_to_exitcode(int(fields[49])) if len(fields)>49 else None
                    return interrupted(int(pid), "child exited", code)
                if loading and not loading.exists() and load_seconds and time.monotonic()-start>load_seconds:
                    if os.getpgid(int(pid))!=int(pid): raise RuntimeError("The timed job has no private process group")
                    os.killpg(int(pid),signal.SIGKILL)
                    marker.with_suffix('.timeout').write_text(str(load_seconds)+'\n')
                    return False
            elif marker.with_suffix('.exit.json').is_file():
                return False
            elif self.process.poll() is not None:
                # The server exited before handing off this job. Once the fork
                # has a PID it can finish and commit receipts on its own.
                return interrupted(self.process.pid, "server exited before fork receipt", self.process.returncode)
            elif self.dmtcp is not None and time.monotonic()-start > 60:
                return interrupted(self.process.pid, 'restored HOL did not write a fork receipt')
            time.sleep(.25)
        return True

    def close(self):
        if self.process.poll() is None:
            try:
                self.send("exit 0;;")
            except BrokenPipeError:
                pass
            self.process.wait()
        if self.dmtcp is None:
            self.log.close()
        else:
            self.dmtcp.close()
        self.temp.cleanup()


class DeferredHOL:
    """Start a frozen independent server only when a proof actually needs reading."""
    def __init__(self, factory):
        self.factory = factory
        self.lock = Lock()
        self.server = None

    def start(self, *args):
        with self.lock:
            if self.server is None:
                self.server = self.factory()
        return self.server.start(*args)

    def wait(self, job, **limits):
        return self.server.wait(job, **limits)

    def close(self):
        if self.server is not None:
            self.server.close()

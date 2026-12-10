"""Fork isolated jobs from a stock or observed HOL Light core."""
import os
import signal
from pathlib import Path
import subprocess
import tempfile
import time
from threading import Lock

from run_hol_miz3 import ml_string, runtime_snapshot, stage_checkout, stage_runtime


class WarmHOL:
    def __init__(self, root, work, observed, *, preparation="", runtime=None, core_files=(), local_sites=()):
        self.write_lock = Lock()
        self.temp = tempfile.TemporaryDirectory(prefix="native-miz3-")
        self.base = Path(self.temp.name)
        self.root = self.base / "hol"
        self.root.mkdir()
        stage_checkout(root,self.root,runtime if runtime is not None else runtime_snapshot(root),
                       observed=observed,core_files=core_files,local_sites=local_sites)
        env = dict(os.environ, HOLLIGHT_DIR=str(self.root), HOLLIGHT_USE_MODULE="0", MIZ3_BATCH="1")
        args = [str(root/"ocaml-hol"), "-I", str(self.root)]
        if env.get("OCAML_TOPLEVEL_PATH"):
            args += ["-I", env["OCAML_TOPLEVEL_PATH"]]
        args += ["-init", str(self.root/"hol.ml")]
        self.log = (work/("observer.log" if observed else "reader.log")).open("wb")
        self.process = subprocess.Popen(args, stdin=subprocess.PIPE, stdout=self.log, stderr=subprocess.STDOUT,
                                        cwd=self.root, env=env, text=True)
        self.ready = self.base/"ready"
        self.failed = self.base/"failed"
        setup = self.base/"prepare.ml"
        setup.write_text('loadt "miz3/miz3_warm_worker.ml";;\n'+preparation)
        self.send('use_file_raise_failure := true;;\nlet () = try loadt '+ml_string(setup)+
                  '; close_out (open_out '+ml_string(self.ready)+') with ex -> prerr_endline (Printexc.to_string ex); close_out (open_out '+ml_string(self.failed)+');;')
        self.send('Sys.set_signal Sys.sigchld Sys.Signal_ignore;;')

    def send(self, command):
        with self.write_lock:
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
        for file in (marker, pidfile):
            file.unlink(missing_ok=True)
        script.write_text('Sys.set_signal Sys.sigchld Sys.Signal_default;;\n'+source+
                          '\nlet () = close_out (open_out '+ml_string(marker)+');;\n')
        self.send(f'miz3_launch {ml_string(script)} {ml_string(directory/(tag+".log"))} {ml_string(pidfile)};;')
        return marker,pidfile

    def wait(self, job, *, loading=None, load_seconds=None):
        marker, pidfile = job
        start=time.monotonic()
        while not marker.is_file():
            if pidfile.exists() and (pid := pidfile.read_text().strip()):
                process=Path("/proc",pid,"stat")
                try: alive=process.read_text().rsplit(")",1)[1].split()[0]!="Z"
                except FileNotFoundError: alive=False
                if not alive: return marker.is_file()
                if loading and not loading.exists() and load_seconds and time.monotonic()-start>load_seconds:
                    if os.getpgid(int(pid))!=int(pid): raise RuntimeError("The timed job has no private process group")
                    os.killpg(int(pid),signal.SIGKILL)
                    marker.with_suffix('.timeout').write_text(str(load_seconds)+'\n')
                    return False
            elif self.process.poll() is not None:
                # The server exited before handing off this job. Once the fork
                # has a PID it can finish and commit receipts on its own.
                return marker.is_file()
            time.sleep(.25)
        return True

    def close(self):
        if self.process.poll() is None:
            self.send("exit 0;;")
            self.process.wait()
        self.log.close()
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

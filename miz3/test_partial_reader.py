"""Check interruption boundaries using the ordinary HOL reader's on-disk format."""
from hashlib import md5, sha256
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from zipfile import ZipFile

from hol_miz3_worker import WarmHOL
from run_hol_miz3 import archive_runtime
from run_hol_miz3_corpus import archive_profile, checkpoint_reader, recover_reader, start_reader_receipts


class ReaderInterruptionTests(unittest.TestCase):
    def test_runtime_snapshot_survives_a_later_run(self):
        with tempfile.TemporaryDirectory() as name:
            output = Path(name)
            module = 'reader.ml'
            snapshots = (b'let reader = 1;;\n', b'let reader = 2;;\n')
            for body in snapshots:
                digest = sha256(body).hexdigest()
                self.assertEqual(archive_runtime({module: body}, output), f'{module}\t{digest}\n')
            for body in snapshots:
                digest = sha256(body).hexdigest()
                self.assertEqual((output / 'modules' / (digest + '.ml')).read_bytes(), body)

    def test_fork_finishes_after_the_server_exits(self):
        with tempfile.TemporaryDirectory() as name:
            path = Path(name)
            marker, pidfile = path/'done', path/'pid'
            worker = WarmHOL.__new__(WarmHOL)
            with subprocess.Popen([sys.executable,'-c','pass']) as server:
                server.wait()
                worker.process = server
                self.assertFalse(worker.wait((marker, pidfile)))
                code = 'import pathlib,sys,time; time.sleep(.1); pathlib.Path(sys.argv[1]).touch()'
                with subprocess.Popen([sys.executable,'-c',code,str(marker)]) as child:
                    pidfile.write_text(str(child.pid))
                    self.assertTrue(worker.wait((marker, pidfile)))

    def test_closed_parent_pipe_preserves_written_proofs_before_reader_fork(self):
        from threading import Lock
        with tempfile.TemporaryDirectory() as name:
            run=Path(name)
            worker=WarmHOL.__new__(WarmHOL)
            worker.ready=run/'ready';worker.ready.touch()
            worker.write_lock=Lock()
            worker.solver_scratch=False
            worker.dmtcp=None
            with subprocess.Popen([sys.executable,'-c','pass'],stdin=subprocess.PIPE,text=True) as server:
                server.wait()
                worker.process=server
                proofs=run/'proofs';proofs.mkdir()
                written='proof that still requires independent reading'
                (proofs/'test.miz').write_text(written)
                (run/'original.ok').touch()
                (run/'independent.ok').touch()
                job=worker.start(run,'()', 'independent')
                self.assertFalse(worker.wait(job))
                self.assertFalse((run/'independent.ok').exists())
                receipt=json.loads((run/'independent.exit.json').read_text())
                self.assertEqual(receipt['pid'],server.pid)
                self.assertIn('before fork receipt',receipt['state'])
                self.assertFalse((run/'disk.tsv').exists())
                archive=run.parent/(run.name+'.zip')
                try:
                    archive_profile(run,archive)
                    with ZipFile(archive) as z:
                        self.assertEqual(z.read('proofs/test.miz').decode(),written)
                        self.assertIn('independent.exit.json',z.namelist())
                        self.assertNotIn('disk.tsv',z.namelist())
                finally:
                    archive.unlink(missing_ok=True)
                    try:
                        server.stdin.close()
                    except BrokenPipeError:
                        pass

    def test_only_current_dependency_closed_receipts_are_accepted(self):
        with tempfile.TemporaryDirectory() as name:
            run = Path(name)
            proofs = run/'proofs'
            proofs.mkdir()
            ids = ['@binding:file.ml:1:0:'+letter+':0' for letter in 'ABCDEFGH']
            keys = [md5(i.encode()).hexdigest() for i in ids]
            rows = []
            for index, (ident, key) in enumerate(zip(ids, keys)):
                dep = {2:ids[1], 3:ids[2]}.get(index,'')
                rows.append('\t'.join([ident,'checked','',dep]))
                (proofs/(key+'.sequent')).write_text(ident)
                (proofs/(key+'.miz')).write_text('written '+ident)
            (proofs/'checked.tsv').write_text('\n'.join(rows)+'\n')
            (run/'inventory.tsv').write_text(''.join(i+'\t'+k+'\n' for i,k in zip(ids,keys)))
            parts = run/'disk.tsv.parts'
            parts.mkdir()
            (parts/keys[1]).write_text(ids[1]+'\tchecked\n')
            (run/'independent-loaded.ok').touch()
            start_reader_receipts(run)
            self.assertFalse(parts.exists())
            self.assertFalse((run/'independent-loaded.ok').exists())
            parts.mkdir()
            for index in (0,2,3):
                (parts/keys[index]).write_text(ids[index]+'\tchecked\n')
            (parts/(keys[1]+'.tmp')).write_text(ids[1]+'\tchecked\n')
            (parts/keys[4]).write_text(ids[0]+'\tchecked\n')
            (parts/keys[5]).write_text(ids[5]+'\tchecked')
            (parts/keys[6]).write_text(ids[6]+'\ttimeout 240s\n')
            (parts/keys[7]).write_text(ids[7]+'\tchecked\n')
            (proofs/(keys[7]+'.miz')).unlink()
            (run/'original.ok').touch()
            self.assertFalse(recover_reader(run))
            self.assertFalse((run/'disk.tsv').exists())
            (run/'independent-loaded.ok').touch()
            self.assertTrue(recover_reader(run))
            provenance = '\t'.join((ids[0], md5(('written '+ids[0]).encode()).hexdigest(), keys[0]))+'\n'
            (proofs/(keys[0]+'.exported.tsv')).write_text(provenance)
            (run/'profile.json').write_text('{}\n')
            (run/'toolchain-runtime.tsv').touch()
            destination=run/'checkpoint'
            self.assertEqual(checkpoint_reader(run,destination),1)
            checkpoint,=list((destination/'archives').glob('*.zip'))
            with ZipFile(checkpoint) as evidence:
                self.assertEqual(evidence.read('proofs/'+keys[0]+'.exported.tsv').decode(),provenance)
            report = dict(row.split('\t') for row in (run/'disk.tsv').read_text().splitlines())
            self.assertEqual(list(report.values()), [
                'checked', 'interrupted before independent receipt',
                'missing independently checked prerequisite', 'missing independently checked prerequisite',
                'invalid independent receipt', 'invalid independent receipt', 'timeout 240s',
                'missing original inventory or proof'])
            self.assertEqual(json.loads((run/'reader-interruption.json').read_text())['statuses']['checked'],1)
            with tempfile.TemporaryDirectory() as output:
                path = Path(output)/'profile.zip'
                archive_profile(run,path)
                with ZipFile(path) as evidence:
                    self.assertIn('independent-loaded.ok',evidence.namelist())
                    self.assertEqual(evidence.read('disk.tsv.parts/'+keys[0]),(ids[0]+'\tchecked\n').encode())
                    self.assertNotIn('disk.tsv.parts/'+keys[1]+'.tmp',evidence.namelist())
            (run/'original.ok').unlink()
            (run/'original-loaded.ok').touch()
            self.assertFalse(recover_reader(run))
            (run/'interruption.json').write_text('{}\n')
            (proofs/'results.tsv').write_bytes((proofs/'checked.tsv').read_bytes())
            self.assertTrue(recover_reader(run))
            (proofs/(keys[0]+'.sequent')).write_text('changed')
            with self.assertRaisesRegex(ValueError,'Original sequent differs'):
                recover_reader(run)


if __name__ == '__main__':
    unittest.main()

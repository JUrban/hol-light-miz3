"""Index completed kernel receipts from an interrupted import without promoting guesses."""
import hashlib
import json
from pathlib import Path
import tempfile
import unittest
from zipfile import ZipFile

from run_hol_miz3_corpus import archive_profile, has_proofs_to_check, recover_partial_producer


class InterruptedProducerTests(unittest.TestCase):
    def test_builds_a_dependency_closed_partial_manifest(self):
        with tempfile.TemporaryDirectory() as tmp:
            directory = Path(tmp)/'run'
            proofs = directory/'proofs'
            proofs.mkdir(parents=True)
            (directory/'original-loaded.ok').touch()
            a,b,c,d,e = ['@binding:test.ml:1:0:'+letter+':0' for letter in 'ABCDE']
            def original(i):
                return ('original '+i).encode()
            def receipt(i, deps='', claimed=None):
                key = hashlib.md5(i.encode()).hexdigest()
                (proofs/(key+'.tsv')).write_text(i+'\tchecked\t\t'+deps+'\n')
                (proofs/(key+'.miz')).write_text('written '+i)
                (proofs/(key+'.sequent')).write_bytes(original(i) if claimed is None else claimed)
            inventory = [b,a,c,d]
            (directory/'inventory.tsv').write_text(''.join(
                i+'\t'+hashlib.md5(original(i)).hexdigest()+'\n' for i in inventory))
            receipt(a)
            receipt(b,a)
            receipt(c,claimed=b'wrong original')
            receipt(d,e)
            self.assertTrue(recover_partial_producer(directory))
            self.assertTrue(has_proofs_to_check(directory))
            ids = [row.split('\t',1)[0] for row in (proofs/'checked.tsv').read_text().splitlines()]
            self.assertEqual(ids,[a,b])
            self.assertEqual(set(json.loads((directory/'interruption.json').read_text())['skipped']),{c,d})
            self.assertFalse((directory/'disk.tsv').exists())
            archive = Path(tmp)/'evidence.zip'
            archive_profile(directory,archive)
            with ZipFile(archive) as z:
                self.assertIn('original-loaded.ok',z.namelist())
                self.assertIn('proofs/'+hashlib.md5(c.encode()).hexdigest()+'.tsv',z.namelist())

    def test_failed_proof_needs_no_second_hol_load(self):
        with tempfile.TemporaryDirectory() as tmp:
            directory=Path(tmp)
            proofs=directory/'proofs'
            proofs.mkdir()
            (proofs/'results.tsv').write_text('example\tcheck_failed\tinvalid term\t\n')
            (proofs/'checked.tsv').touch()
            self.assertFalse(has_proofs_to_check(directory))
            self.assertEqual((directory/'disk.tsv').read_bytes(),b'')
            self.assertEqual(json.loads((directory/'disk-plan.json').read_text())['proofs_written'],0)
            (proofs/'checked.tsv').write_text('example\tchecked\t\t\n')
            with self.assertRaises(ValueError):
                has_proofs_to_check(directory)

    def test_unloaded_source_is_never_promoted(self):
        with tempfile.TemporaryDirectory() as tmp:
            directory=Path(tmp)
            (directory/'proofs').mkdir()
            (directory/'inventory.tsv').touch()
            self.assertFalse(recover_partial_producer(directory))
            self.assertFalse((directory/'proofs/checked.tsv').exists())


if __name__ == '__main__':
    unittest.main()

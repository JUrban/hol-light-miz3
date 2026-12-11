"""Index completed kernel receipts from an interrupted import without promoting guesses."""
import hashlib
import json
from pathlib import Path
import tempfile
import unittest
from zipfile import ZipFile

from run_hol_miz3_corpus import archive_profile, checkpoint_reader, has_proofs_to_check, inventoried_sources, recover_partial_producer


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

    def test_reader_checkpoint_waits_for_each_premise(self):
        with tempfile.TemporaryDirectory() as temp:
            root=Path(temp)
            run=root/'observed'
            proofs=run/'proofs'
            parts=run/'disk.tsv.parts'
            proofs.mkdir(parents=True)
            parts.mkdir()
            ids=['@binding:test.ml:1:0:'+n+':0' for n in ('A','B','C')]
            keys=[hashlib.md5(i.encode()).hexdigest() for i in ids]
            rows=[ids[0]+'\tchecked\t\t',ids[1]+'\tchecked\t\t'+ids[0],ids[2]+'\tchecked\t\t']
            (proofs/'checked.tsv').write_text('\n'.join(rows)+'\n')
            (run/'profile.json').write_text(json.dumps({
                'profile':'test','roots':['test.ml'],'scope':'selected bindings',
                'complete_source_inventories':['test.ml','helpers.ml']}))
            (run/'toolchain-runtime.tsv').write_text('source\tsha\n')
            inventory=[]
            for i,key in zip(ids,keys):
                text=('sequent '+i).encode()
                (proofs/(key+'.sequent')).write_bytes(text)
                (proofs/(key+'.miz')).write_text('proof '+i)
                inventory.append(i+'\t'+hashlib.md5(text).hexdigest())
            (run/'inventory.tsv').write_text('\n'.join(inventory)+'\n')
            (run/'original.ok').touch()
            with self.assertRaises(ValueError):checkpoint_reader(run,root/'out')
            (run/'independent-loaded.ok').touch()
            (parts/keys[1]).write_text(ids[1]+'\tchecked\n')
            (parts/keys[2]).write_text(ids[2]+'\tchecked\n')
            (parts/(keys[0]+'.tmp')).write_text(ids[0]+'\tchecked\n')
            self.assertEqual(checkpoint_reader(run,root/'out'),1)
            path=next((root/'out/archives').glob('*.zip'))
            with ZipFile(path) as z:
                self.assertEqual(z.read('disk.tsv').decode(),ids[2]+'\tchecked\n')
                meta=json.loads(z.read('profile.json'))
                self.assertEqual(meta['scope'],'selected bindings')
                self.assertEqual(inventoried_sources(meta,['test.ml','helpers.ml']),set())
            (parts/keys[0]).write_text(ids[0]+'\tchecked\n')
            self.assertEqual(checkpoint_reader(run,root/'out'),3)
            with ZipFile(path) as z:
                self.assertEqual(z.read('proofs/checked.tsv').decode(),'\n'.join(rows)+'\n')
            (proofs/(keys[2]+'.sequent')).write_text('different')
            with self.assertRaises(ValueError):checkpoint_reader(run,root/'out')

    def test_scoped_inventory_requires_an_original_load(self):
        loaded=['first.ml','second.ml','library/visited.ml','elsewhere.ml']
        meta={'scope':'selected bindings','complete_source_inventories':
              ['first.ml','second.ml','library/visited.ml','library/unvisited.ml']}
        self.assertEqual(inventoried_sources(meta,loaded),set(loaded[:3]))
        legacy={'scope':'selected bindings','complete_source_inventory':'second.ml'}
        self.assertEqual(inventoried_sources(legacy,loaded),{'second.ml'})
        self.assertEqual(inventoried_sources(legacy,[]),set())

    def test_driver_prefix_keeps_only_complete_file_inventories(self):
        files=['driver.ml','entry.ml','earlier.ml']
        meta={'scope':'selected bindings','complete_source_inventories':files,
              'ordinary_source_prefixes':{
                  'driver.ml':{'prefix_sha256':'driver-prefix','original_sha256':'driver-full'},
                  'entry.ml':{'prefix_sha256':'entry-prefix','original_sha256':'entry-full'}}}
        self.assertEqual(inventoried_sources(meta,files),{'earlier.ml'})

    def test_unloaded_source_is_never_promoted(self):
        with tempfile.TemporaryDirectory() as tmp:
            directory=Path(tmp)
            (directory/'proofs').mkdir()
            (directory/'inventory.tsv').touch()
            self.assertFalse(recover_partial_producer(directory))
            self.assertFalse((directory/'proofs/checked.tsv').exists())


if __name__ == '__main__':
    unittest.main()

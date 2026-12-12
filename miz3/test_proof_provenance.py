"""Exercise provenance for unchanged text, corrected text and older archives."""

from hashlib import md5, sha256
from io import BytesIO
import json
import unittest
from zipfile import ZipFile

from miz3_proof_provenance import ProofProvenance


class ProofProvenanceTest(unittest.TestCase):
    def report(self, variants, corrupt_sequent=False, history=None):
        storage = BytesIO()
        rows = ['selector\tproof\tsequent_sha256\tproof_sha256\tpresentation\n']
        with ZipFile(storage, 'w') as archive:
            for index, (flags, emitted, repaired, legacy) in enumerate(variants):
                selector = f'@binding:demo.ml:4:4:THEOREM{index}:0'
                prefix = f'runs/batch/run{index}/'
                stem = prefix + 'proofs/' + md5(selector.encode()).hexdigest()
                proof, sequent = b'checked proof', b'original full sequent'
                archive.writestr(stem + '.miz', proof)
                archive.writestr(stem + '.sequent', sequent)
                archive.writestr(prefix + 'disk.tsv', selector + '\tchecked\n')
                checked = f'{selector}\tchecked\t{flags}\t\n'
                archive.writestr(prefix + 'proofs/checked.tsv', checked)
                profile = {'source_compatibility': {'edits': ['source repair']} if repaired else None}
                if history:
                    profile['ordinary_forks_parent_and_child_pid'] = {'producer': [10, 11], 'reader': [10, 12]}
                    for marker in ('original-loaded.ok', 'independent-loaded.ok'):
                        archive.writestr(prefix + marker, '')
                    inventory = md5(sequent if history != 'wrong-sequent' else b'other sequent').hexdigest()
                    archive.writestr(prefix + 'inventory.tsv', f'{selector}\t{inventory}\n')
                    archive.writestr(prefix + 'proofs/results.tsv', checked if history != 'wrong-result' else '')
                    completed = 'MIZ3_BATCH_COMPLETE\n' if history != 'interrupted' else ''
                    archive.writestr(prefix + 'original.log', 'MIZ3_BATCH_BEGIN 1 source bindings\n' + completed)
                if legacy:
                    profile['presentation_renderer'] = 'archived fingerprint'
                    archive.writestr(prefix + 'toolchain-runtime.tsv', '')
                archive.writestr(prefix + 'profile.json', json.dumps(profile))
                if emitted is not None:
                    original = b'other sequent' if corrupt_sequent else sequent
                    archive.writestr(stem + '.exported.tsv', '\t'.join(
                        (selector, md5(emitted).hexdigest(), md5(original).hexdigest())) + '\n')
                rows.append('\t'.join((selector, stem + '.miz', sha256(sequent).hexdigest(),
                                       sha256(proof).hexdigest(), 'readable-structured')) + '\n')
            archive.writestr('source-proofs.tsv', ''.join(rows))
        with ZipFile(storage) as archive:
            return ProofProvenance(archive, ['demo.ml', 'empty.ml'])

    def test_origins_and_history(self):
        report = self.report([
            ('readable-structured', b'checked proof', False, False),
            ('readable-structured', b'generated earlier', False, False),
            ('readable-structured,hand-edited', b'generated earlier', True, False),
            ('upstream-miz3', None, False, False),
            ('readable-structured', None, False, True),
            ('readable-structured', None, False, False),
        ])
        self.assertEqual(report.summary(), dict(proofs=6, exporter_recorded=1, archived_automatic=1,
                         hand_edited=1, upstream_miz3=1, changed_after_export=1, unknown=1,
                         repaired_source_context=1))
        self.assertEqual(report.file_rows()[1], ('empty.ml', 0, 0, 0, 0, 0, 0, 0, 0))
        history = report.history()
        self.assertEqual(history, report.history(history, history))

    def test_different_sequent_rejected(self):
        with self.assertRaisesRegex(ValueError, 'different original proof or sequent'):
            self.report([('readable-structured', b'checked proof', False, False)], corrupt_sequent=True)

    def test_completed_producer_history(self):
        proof = ('readable-structured', None, False, False)
        recovered = ('readable-structured,recovered-written-proof', None, False, False)
        report = self.report([proof, recovered], history='complete')
        self.assertEqual([row[3] for row in report.proofs], ['archived_automatic', 'unknown'])
        self.assertTrue(report.proofs[0][-1].endswith('/proofs/results.tsv'))
        for history in ('wrong-sequent', 'wrong-result', 'interrupted'):
            with self.subTest(history=history):
                report = self.report([proof], history=history)
                self.assertEqual(report.proofs[0][3], 'unknown')


if __name__ == '__main__':
    unittest.main()

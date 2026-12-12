"""Exercise provenance for unchanged text, corrected text and older archives."""

from hashlib import md5, sha256
from io import BytesIO
import json
import unittest
from zipfile import ZipFile

from miz3_proof_provenance import ProofProvenance


class ProofProvenanceTest(unittest.TestCase):
    def report(self, variants, corrupt_sequent=False):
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
                archive.writestr(prefix + 'proofs/checked.tsv', f'{selector}\tchecked\t{flags}\t\n')
                profile = {'source_compatibility': {'edits': ['source repair']} if repaired else None}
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


if __name__ == '__main__':
    unittest.main()

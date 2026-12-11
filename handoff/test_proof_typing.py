"""Regression tests for the saved-proof typing tables."""

from collections import Counter
from hashlib import sha256
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'miz3'))
from miz3_typing_stats import TypingStats, typed_symbols


class ProofTypingTests(unittest.TestCase):
    def test_atom_spellings_and_other_colons(self):
        proof = rb'''!(x:real) (x :num) (v':(A,B)sum) (_0:num).
((!) :(A->bool)->bool) (& :num->real) ((*) :real->real->real)
((f x) :real) (:num) (**) (f_+ :?37) (after_operator:real)
let x be real; :: (line_comment:real)
(* (comment:real) (* (nested:bool) *) (more:num) *)
qed by TAC "(string:A) \"(escaped:A)\"", MP_TAC `(z :real)`;
'''
        self.assertEqual(typed_symbols(proof), Counter({
            'x': 2, "v'": 1, '_0': 1, '!': 1, '&': 1, '*': 1,
            'f_+': 1, 'after_operator': 1, 'z': 1,
        }))

    def test_scopes_and_history(self):
        def add(stats, file, selector, body):
            stats.add(dict(file=file, selector=selector, proof_sha256=sha256(body).hexdigest()), body)

        baseline = TypingStats()
        add(baseline, 'a.ml', 'FIRST', b'(x:real) (x:num) (y:real)')
        current = TypingStats()
        add(current, 'a.ml', 'FIRST', b'(x:real)')
        add(current, 'a.ml', 'SECOND', b'x = x')
        add(current, 'b.ml', 'THIRD', b'(x:real)')
        current.by_file['empty.ml']
        self.assertIn('empty.ml\t0\t0\t0\n', current.report('files'))
        self.assertIn('a.ml\t2\t1\t1\n', current.report('files'))
        self.assertIn('a.ml\tSECOND\t0\t0\n', current.report('proofs'))
        self.assertEqual(current.report('symbols'), 'symbol\tcount\nx\t2\n')
        self.assertEqual(current.compare(baseline).splitlines()[1:], ['a.ml\tFIRST\t3\t1\t-2'])
        self.assertNotEqual(baseline.snapshot(), current.snapshot())
        history = current.history(baseline.history())
        self.assertEqual(history, current.history(history))
        self.assertEqual(len(history.splitlines()), 5)


if __name__ == '__main__':
    unittest.main()

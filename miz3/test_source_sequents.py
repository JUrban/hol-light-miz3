"""Regression checks for comparing archived HOL type-variable contexts."""
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory

from build_miz3_sources import conjunct_statement, invented_type_key, statement_prefix
from run_hol_miz3 import phrase_prefixes, stage_prefixes
from verify_miz3_corpus import verification_context


class SourceSequentTests(unittest.TestCase):
    def test_reusing_a_source_receipt_requires_the_same_proof_inputs(self):
        with TemporaryDirectory() as directory:
            base = Path(directory)
            tree, stock, output = base/'tree', base/'stock', base/'output'
            ref = tree/'miz3-reference'
            facts = ref/'prerequisites'
            for folder in (facts,stock,tree/'miz3'):
                folder.mkdir(parents=True)
            for name in ('original-sequents.zip','revision.txt','correspondence.jsonl'):
                (ref/name).write_bytes(b'original')
            inputs = [stock/'dependency.ml',tree/'main.ml',tree/'miz3/check.ml',facts/'lemma.miz',ref/'original-sequents.zip']
            for path in inputs:
                path.write_bytes(b'original')
            def fingerprint():
                return verification_context(tree,stock,tree,output,built_from_tree=False)
            expected = fingerprint()
            for path in inputs:
                with self.subTest(path=path):
                    path.write_bytes(b'changed')
                    self.assertNotEqual(fingerprint(),expected)
                    path.write_bytes(b'original')
                    self.assertEqual(fingerprint(),expected)

    def test_original_phrase_context_preserves_the_upstream_tree(self):
        with TemporaryDirectory() as directory:
            base = Path(directory)
            root, shadow = base / 'original', base / 'shadow'
            (root / 'Logic').mkdir(parents=True)
            shadow.mkdir()
            (shadow / 'Logic').symlink_to(root / 'Logic', target_is_directory=True)
            file, driver = 'Logic/article.ml', 'Logic/make.ml'
            full = b'let EARLIER = TRUTH;;\nlet LATER = TRUTH;;\n'
            (root / file).write_bytes(full)
            command = b'loadt "Logic/article.ml";;'
            (root / driver).write_bytes(command + b'\nloadt "Logic/next.ml";;\n')
            spans = base / 'spans'
            pos = full.index(b'TRUTH')
            spans.write_text(f'{file}\t1\t4\tEARLIER\t{pos}\t{pos+5}\t-1\t-1\tEARLIER\n')
            selector = '@binding:Logic/article.ml:1:4:EARLIER:0'
            prefixes = phrase_prefixes(root, driver, selector, spans)
            stage_prefixes(shadow, prefixes)
            self.assertEqual((shadow / file).read_bytes(), full.splitlines()[0])
            self.assertEqual((shadow / driver).read_bytes(), command)
            self.assertEqual((root / file).read_bytes(), full)
            self.assertEqual(phrase_prefixes(root, file, selector, spans), {file: prefixes[file]})
            outer='suite.ml'
            before=b'needs "Logic/prerequisite.ml";;\nneeds "Logic/make.ml";;'
            (root/outer).write_bytes(before+b'\nneeds "Logic/after.ml";;\n')
            self.assertEqual(phrase_prefixes(root,outer,selector,spans,via=[driver]),
                             {**prefixes,outer:before})
            with self.assertRaises(ValueError):
                phrase_prefixes(root,outer,selector,spans,via=[driver,driver])
            (root / driver).write_bytes(command + b'\n' + command)
            with self.assertRaises(ValueError):
                phrase_prefixes(root, driver, selector, spans)
            with self.assertRaises(ValueError):
                phrase_prefixes(root,outer,selector,spans,via=[driver])

    def test_only_a_bijection_of_fresh_types_is_allowed(self):
        source = b't3:fun[v2:?3t3:fun[v2:?4v2:?3]]'
        renamed = b't3:fun[v3:?91t3:fun[v4:?208v3:?91]]'
        self.assertEqual(invented_type_key(source), invented_type_key(renamed))
        collapsed = b't3:fun[v2:?3t3:fun[v2:?3v2:?3]]'
        self.assertNotEqual(invented_type_key(source), invented_type_key(collapsed))
        self.assertNotEqual(invented_type_key(b'v1:A'), invented_type_key(b'v2:?3'))

    def test_direct_source_keeps_one_unambiguous_by_clause(self):
        def prefix(text):
            return statement_prefix((text,b'raw','','','',frozenset(),False,'readable-direct'))
        self.assertEqual(prefix(b'!n. n=n by REFL_TAC;\n'), b'!n. n=n ')
        self.assertEqual(prefix(b'T\n  by TRUTH;\n'), b'T\n  ')
        self.assertEqual(prefix(b'T by SOME_RULE "x by y";\n'), b'')

    def test_conjunct_statement_uses_only_the_earlier_conclusion(self):
        self.assertEqual(conjunct_statement(b'CONJUNCT1 swapseq_RULES'),
                         b'fst (dest_conj (concl swapseq_RULES))')
        self.assertEqual(conjunct_statement(b" CONJUNCT2 Library.rule' "),
                         b"snd (dest_conj (concl Library.rule'))")
        for expression in (b'CONJUNCT1 (new_definition x)', b'CONJUNCT1 p q', b'CONJUNCT12 p'):
            self.assertIsNone(conjunct_statement(expression))

    def test_names_are_read_at_their_declared_length(self):
        for tag in (b'f', b'c'):
            self.assertNotEqual(invented_type_key(tag + b'5:v2:?3v1:A'),
                                invented_type_key(tag + b'5:v2:?4v1:A'))
        with self.assertRaises(ValueError):
            invented_type_key(b'v5:?3')


if __name__ == '__main__':
    unittest.main()

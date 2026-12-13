"""Regression checks for comparing archived HOL type-variable contexts."""
import unittest
from pathlib import Path
from hashlib import sha256
import subprocess
from tempfile import TemporaryDirectory
from zipfile import ZipFile

from build_miz3_sources import (accept_scope, derived_statement, generate, invented_type_key, key,
                                module_fact_arguments, statement_prefix)
from miz3_proof_sites import compare_sites
from run_hol_miz3 import phrase_prefixes, stage_prefixes
from package_hol_miz3_corpus import scopes
from verify_miz3_corpus import verification_context
from verify_miz3_sources import returned_source_files


class SourceSequentTests(unittest.TestCase):
    def test_completing_a_forwarded_tuple_keeps_separately_checked_initializers(self):
        original = (b'let FIRST,SECOND =\n'
                    b'  let helper = prove (`T`, ACCEPT_TAC TRUTH) in\n'
                    b'  let FIRST = prove (`T`, ACCEPT_TAC helper) in\n'
                    b'  let SECOND = prove (`T`, ACCEPT_TAC FIRST) in\n'
                    b'  FIRST,SECOND;;\n')
        file = 'source.ml'
        outer_start = original.index(b'let helper')
        outer_stop = original.index(b';;')
        local_start = original.index(b'prove', outer_start)
        first_start = original.index(b'prove', original.index(b'  let FIRST'))
        second_start = original.index(b'prove', original.index(b'  let SECOND'))
        local = f'__miz3_local_{local_start}'
        local_column = local_start - original.index(b'\n') - 1
        proof = (b'T by TRUTH;\n', b'T', 'fixture', (), '', frozenset(), False, 'readable-direct')
        proofs = {f'@binding:{file}:2:{local_column}:{local}:0': proof}
        spans = []
        for line, column, name, start in ((2, local_column, local, local_start),
                                         (1, 4, 'FIRST', first_start),
                                         (1, 10, 'SECOND', second_start)):
            stop = original.index(b') in', start) + 1
            tactic = original.index(b'ACCEPT_TAC', start)
            row = f'{file}\t{line}\t{column}\t{name}\t{start}\t{stop}\t{tactic}\t{stop-1}\t{name}\n'
            if line == 1:
                spans.append(f'{file}\t{line}\t{column}\t{name}\t{outer_start}\t{outer_stop}\t-1\t-1\t(FIRST,SECOND)\n')
                row = f'!\tforwarded\t{outer_start}\t{outer_stop}\t{row}'
            spans.append(row)
        first = f'@binding:{file}:1:4:FIRST:0'
        second = f'@binding:{file}:1:10:SECOND:0'
        proofs[first] = proof
        with TemporaryDirectory() as directory:
            base = Path(directory)
            stock, tree = base/'stock', base/'rewritten'
            stock.mkdir()
            (stock/file).write_bytes(original)
            subprocess.run(['git', 'init', '-q'], cwd=stock, check=True)
            subprocess.run(['git', 'add', file], cwd=stock, check=True)
            subprocess.run(['git', '-c', 'user.name=Test', '-c', 'user.email=test@example.invalid',
                            'commit', '-qm', 'Initial fixture'], cwd=stock, check=True)
            table = base/'spans.tsv'
            table.write_text(''.join(spans))
            partial = generate(stock, base/'partial', table, proofs)
            self.assertEqual({row['selector'] for row in partial}, proofs.keys())
            proofs[second] = proof
            completed = generate(stock, tree, table, proofs)
            self.assertEqual({row['selector'] for row in completed}, proofs.keys())
            original_ranges = {row['selector']: row['original'] for row in completed}
            self.assertTrue(all(original_ranges[row['selector']] == row['original'] for row in partial))
            self.assertIn(b'  FIRST,SECOND;;', (tree/file).read_bytes())

    def test_outer_rendering_preserves_a_separately_checked_initializer(self):
        original = (b'let OUTER = prove (`T`,\n'
                    b'  let lemma = prove (`T`, ACCEPT_TAC TRUTH) in\n'
                    b'  ACCEPT_TAC lemma);;\n')
        file = 'source.ml'
        outer_start = original.index(b'prove')
        outer_stop = original.rindex(b');;') + 1
        outer_tactic = original.index(b'let lemma')
        inner_start = original.index(b'prove',outer_tactic)
        inner_stop = original.index(b') in') + 1
        inner_tactic = original.index(b'ACCEPT_TAC TRUTH')
        tail_start = original.index(b'ACCEPT_TAC lemma')
        tail_stop = outer_stop - 1
        local = f'__miz3_local_{inner_start}'
        column = inner_start - original.index(b'\n') - 1
        outer = '@binding:source.ml:1:4:OUTER:0'
        inner = f'@binding:source.ml:2:{column}:{local}:0'
        proof = (b'T by TRUTH;\n',b'T','fixture',(),'',frozenset(),False,'readable-direct')
        with TemporaryDirectory() as directory:
            base = Path(directory)
            stock, tree = base/'stock', base/'rewritten'
            stock.mkdir()
            (stock/file).write_bytes(original)
            subprocess.run(['git','init','-q'],cwd=stock,check=True)
            subprocess.run(['git','add',file],cwd=stock,check=True)
            subprocess.run(['git','-c','user.name=Test','-c','user.email=test@example.invalid',
                            'commit','-qm','Initial fixture'],cwd=stock,check=True)
            spans = base/'spans.tsv'
            spans.write_text(f'{file}\t1\t4\tOUTER\t{outer_start}\t{outer_stop}\t{outer_tactic}\t{tail_stop}\tOUTER\n'
                             f'{file}\t2\t{column}\t{local}\t{inner_start}\t{inner_stop}\t{inner_tactic}\t{inner_stop-1}\t{local}\n'
                             f'!\ttactic-tail\t{file}\t{outer_start}\t{outer_stop}\t{tail_start}\t{tail_stop}\t{inner_start}\n')
            rows = generate(stock,tree,spans,{outer:proof,inner:proof})
            self.assertEqual({row['selector'] for row in rows},{outer,inner})
            source = (tree/file).read_bytes()
            self.assertIn(b'let OUTER = prove (`T`,\n  let lemma = Miz3_inline.prove',source)
            self.assertIn(b'in\n  (Miz3_inline.tactic',source)

            spans.write_text('\n'.join(spans.read_text().splitlines()[:2])+'\n')
            tree = base/'retained-tactic'
            dependent = (*proof[:3], (inner,), *proof[4:])
            rows = generate(stock,tree,spans,{outer:dependent,inner:proof},retained_tactic_selectors={outer})
            source = (tree/file).read_bytes()
            self.assertEqual({row['selector'] for row in rows},{outer,inner})
            self.assertIn(b'let OUTER = (fun (goal, (_:tactic)) -> Miz3_inline.prove',source)
            self.assertIn(b'in\n  ACCEPT_TAC lemma);;',source)
            parsed = [(outer_start,outer_stop,'OUTER'),(inner_start,inner_stop,local)]
            _, calls = compare_sites(file,original,source,(sha256(original).hexdigest(),''),parsed,rows)
            self.assertEqual([(entry[4],entry[5]) for entry in calls],[('checked call',outer),('checked call',inner)])

    def test_repackaging_a_release_preserves_runs_without_proofs(self):
        with TemporaryDirectory() as directory:
            path=Path(directory)/'release.zip'
            with ZipFile(path,'w') as z:
                z.writestr('runs/proof/proofs/results.tsv','checked proof')
                z.writestr('runs/compile/profile.json','{}')
                z.writestr('runs/compile/original.log','built and loaded grammar')
                z.writestr('runs/failed/profile.json','{}')
                z.writestr('runs/failed/status.txt','source load failed')
                z.writestr('profiles.tsv','release summary')
            with scopes(path) as sections:
                runs={prefix:{n:read(n) for n in names} for prefix,names,read in sections}
            self.assertEqual(set(runs),{'runs/proof/','runs/compile/','runs/failed/'})
            self.assertEqual(runs['runs/compile/']['original.log'],b'built and loaded grammar')
            self.assertEqual(runs['runs/failed/']['status.txt'],b'source load failed')

    def test_embedded_citation_can_use_an_earlier_unconverted_theorem(self):
        earlier='@binding:source.ml:1:4:M.EARLIER:0'
        target='@binding:source.ml:3:4:M.TARGET:0'
        later='@binding:source.ml:4:4:M.LATER:0'
        body=b'T by M.EARLIER, M.LATER;'
        files={
            'disk.tsv': (target+'\tchecked\n').encode(),
            'inventory.tsv': ''.join(i+'\t'+'a'*32+'\n' for i in (earlier,target,later)).encode(),
            'proofs/results.tsv': (earlier+'\tfailed\tunsupported rule\n').encode(),
            'proofs/checked.tsv': (target+'\tchecked\treadable-direct\t\n').encode(),
            'proofs/'+key(target)+'.miz': body,
            'proofs/'+key(target)+'.sequent': b'T',
        }
        proofs={}
        accept_scope(files.__getitem__,'',proofs,'test')
        self.assertEqual(set(proofs),{target})
        positions={name:[(line,col,True)] for line,col,name in proofs[target][9]}
        self.assertEqual(module_fact_arguments(target,body,positions),b' ~facts:["M.EARLIER",EARLIER]')
        positions['M.EARLIER'].append((2,4,False))
        self.assertEqual(module_fact_arguments(target,body,positions),b'')

    def test_interrupted_driver_returns_require_a_complete_matching_record(self):
        with TemporaryDirectory() as directory:
            work=Path(directory)
            report=work/'returned-files.tsv'
            hashes={'A.ml':'a'*64,'B.ml':'b'*64}
            row='A.ml\t'+hashes['A.ml']+'\n'
            report.write_text(row+'B.ml\tbb')
            self.assertEqual(returned_source_files(work,hashes),set())
            (work/'runtime.tsv').write_text('miz3.ml\t'+'1'*32+'\n')
            self.assertEqual(returned_source_files(work,hashes),{'A.ml'})
            report.write_text(row+'B.ml\t'+hashes['A.ml']+'\n')
            with self.assertRaises(ValueError):
                returned_source_files(work,hashes)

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

    def test_derived_statement_uses_only_the_earlier_conclusion(self):
        self.assertEqual(derived_statement(b" eq_sym "), b"concl eq_sym")
        self.assertEqual(derived_statement(b"M.earlier'"), b"concl M.earlier'")
        self.assertIsNone(derived_statement(b"f earlier"))
        self.assertEqual(derived_statement(b'CONJUNCT1 swapseq_RULES'),
                         b'fst (dest_conj (concl swapseq_RULES))')
        self.assertEqual(derived_statement(b" CONJUNCT2 Library.rule' "),
                         b"snd (dest_conj (concl Library.rule'))")
        for expression in (b'CONJUNCT1 (new_definition x)', b'CONJUNCT1 p q', b'CONJUNCT12 p'):
            self.assertIsNone(derived_statement(expression))

    def test_rewritten_statement_uses_the_source_term(self):
        self.assertEqual(derived_statement(b'REWRITE_RULE[IMP_AND_THM] SUBLIST_TRANS'),
                         b'rhs (concl (REWRITE_CONV [IMP_AND_THM] (concl SUBLIST_TRANS)))')
        self.assertEqual(derived_statement(b" REWRITE_RULE [A.rule; B;] X.t' "),
                         b"rhs (concl (REWRITE_CONV [A.rule; B;] (concl X.t')))")
        for expression in (b'REWRITE_RULE [f x] y', b'REWRITE_RULE [] (f y)', b'REWRITE_RULE [] A;; B'):
            self.assertIsNone(derived_statement(expression))

    def test_names_are_read_at_their_declared_length(self):
        for tag in (b'f', b'c'):
            self.assertNotEqual(invented_type_key(tag + b'5:v2:?3v1:A'),
                                invented_type_key(tag + b'5:v2:?4v1:A'))
        with self.assertRaises(ValueError):
            invented_type_key(b'v5:?3')


if __name__ == '__main__':
    unittest.main()

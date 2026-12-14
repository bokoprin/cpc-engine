from collections import Counter
import unittest

from contexts import classify
from dispatch_matrix import program
from review_pack import allocate, form, reconcile


class ContextTests(unittest.TestCase):
    def test_requires_same_site_scope_and_unique_definition(self):
        rows = ['tu\ta', 'tu\tb', 'template\ta\t7\ta\tX', 'def\ta\t9\tb\tX']
        delta = dict(extra=[], missing=[[['a',7],['a',9]]])
        def label():
            return classify(rows, ['a','b'], delta)[0]['context']
        self.assertEqual(label(), 'unknown')
        rows.append('def\ta\t9\ta\tX')
        self.assertEqual(label(), 'template')
        rows.append('def\ta\t8\ta\tX')
        self.assertEqual(label(), 'unknown')
        with self.assertRaises(ValueError):
            classify(rows, ['a','b','c'], delta)

    def test_dispatch_inventory(self):
        for virtual in (True,False):
            code, truth = program(virtual)
            self.assertEqual(len(truth),600)
            self.assertEqual(len({(i,k) for (i,_),(_,k,_) in truth.items()}),350)
            lines = code.splitlines()
            for (line,v),(value,target,_) in truth.items():
                self.assertIn('__LINE__',lines[line-1])
                self.assertIn(f'return {value};',lines[target-1])
                self.assertIn((line,1-v),truth)


class ReviewTests(unittest.TestCase):
    def setUp(self):
        self.pins = [dict(language='C' if i<15 else 'C++', revision=f'{i+1:040x}',
                          repository=f'example/test{i}.git') for i in range(30)]
        self.slots = allocate(self.pins)

    def test_counts(self):
        self.assertEqual(Counter(s['language'] for s in self.slots), {'C':100,'C++':100})
        self.assertEqual(set(Counter(s['category'] for s in self.slots).values()), {40})
        self.assertEqual(sum(s['min_lines']>=100000 for s in self.slots),60)
        a = form(self.slots)
        self.assertEqual(set(reconcile(self.slots,a,a).values()), {'incomplete'})
        for bad in [a[:-1], a+a]:
            with self.assertRaises(ValueError):
                reconcile(self.slots,a,bad)

    def test_exclusions(self):
        for replacement in [self.pins[1],dict(self.pins[0],repository='test/FFmpeg.git'),
                            dict(self.pins[0],repository='test/curl.git'),
                            dict(self.pins[0],repository='test/SpdLog.git'),
                            dict(self.pins[0],repository='test/lua.git')]:
            with self.assertRaises(ValueError):
                allocate([replacement]+self.pins[1:])

    def test_blank_is_not_empty(self):
        slot = dict(self.slots[4],file='f',symbol='s',condition='all',line=1,
                    source_sha256='a'*64,db_sha256='b'*64)
        a = dict(id=slot['id'],reviewer='A',targets=[],evidence='checked')
        b = dict(a,reviewer='B')
        def status():
            return reconcile([slot],[a],[b])[slot['id']]
        self.assertEqual(status(),'agreement')
        b['reviewer'] = ' a '
        self.assertEqual(status(),'incomplete')
        b['reviewer'] = 'B'
        b['targets'] = None
        self.assertEqual(status(),'incomplete')
        b['targets'] = [dict(file='f',symbol='s',line=2,relation='direct',path_evidence='ref')]
        self.assertEqual(status(),'arbitrate')
        a['targets'] = b['targets']
        self.assertEqual(status(),'check_category')


class RealScaleTests(unittest.TestCase):
    def test_inventory(self):
        import tempfile
        from pathlib import Path
        from scale import database
        from scale_real import inventory
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            file = root/'a.c'
            file.write_text('int x;\nint y;')
            database(root,[file],['clang'])
            before = inventory(root)
            self.assertEqual(before['lines'],2)
            file.write_text('int z;\nint y;')
            self.assertNotEqual(inventory(root),before)
            database(root,[file,file],['clang'])
            with self.assertRaises(ValueError):
                inventory(root)

    def test_negative_pool(self):
        from flow_matrix import score
        a, b = set(range(100)), set(range(100,200))
        r = score(a,b,set(range(1,101)))
        self.assertEqual((r['tp'],r['fp'],r['fn'],r['tn']), (99,1,1,99))
        with self.assertRaises(ValueError):
            score(a,a,set())

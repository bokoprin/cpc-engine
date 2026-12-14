import csv
import json
import tempfile
import unittest
from pathlib import Path

from template_audit import check


class TemplateTest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.graph = Path(tmp.name)
        neo = self.graph / 'neo4j'
        neo.mkdir()
        self.ref = self.graph / 'dispatch.tsv'
        self.ref.write_text('tu\ta.cpp\nkind\ta.cpp\t9\tdependent\nkind\ta.cpp\t9\tdirect\n')
        with (neo / 'nodes_data.csv').open('w', newline='') as f:
            for i, kind in enumerate(('FILE', 'CALL', 'CALL')):
                row = [''] * 15
                row[0], row[1], row[6], row[9], row[10] = i, kind, 'a.cpp', 9, 14
                row[14] = 'DYNAMIC_DISPATCH' if i == 1 else 'STATIC_DISPATCH'
                csv.writer(f).writerow(row)
        (neo / 'edges_data.csv').write_text('2,3,CALL\n')

    def audit(self, ids, **kwargs):
        record = dict(node=1, file='a.cpp', tu='a.cpp', offset=9, length=5,
                      kind='dependent', template_instances=ids)
        record.update(kwargs)
        (self.graph / 'dispatch-sites.ndjson').write_text(json.dumps(record))
        return check(self.graph, self.ref)

    def test_direct_instance(self):
        self.assertEqual(self.audit([2])['counts'], dict(dependent=1, direct=1, with_target=1))

    def test_reject_invalid_links(self):
        for ids in ([2, 2], [1], [3], [True], [], '2'):
            with self.subTest(ids=ids), self.assertRaises(ValueError):
                self.audit(ids)
        with self.assertRaises(ValueError):
            self.audit([2], tu='other.cpp')
        self.ref.write_text('tu\ta.cpp\nkind\ta.cpp\t9\tdependent\n')
        with self.assertRaises(ValueError):
            self.audit([2])

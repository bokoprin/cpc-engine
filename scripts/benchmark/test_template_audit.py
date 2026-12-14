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

    def test_origins_require_exact_inventory_and_graph_edges(self):
        path = self.graph / 'template-instances.ndjson'
        row = dict(pattern=1, node=2, linked=True, origin='definition_in_tu')
        path.write_text(json.dumps(row))
        self.assertEqual(self.audit([2])['outcomes'], dict(linked=1))
        for changes in [dict(linked=False), dict(linked=1), dict(pattern=2),
                        dict(origin='indirect'), dict(origin='pseudo_destructor')]:
            path.write_text(json.dumps(dict(row, **changes)))
            with self.assertRaises(ValueError):
                self.audit([2])
        for n in (0, 2):
            path.write_text((json.dumps(row) + '\n') * n)
            with self.assertRaises(ValueError):
                self.audit([2])

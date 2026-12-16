import json
from pathlib import Path
import tempfile
import unittest

from lifetime_audit import audit


class LifetimeAuditTests(unittest.TestCase):
    def test_matches_both_locations_and_keeps_unconfirmed(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            (root / 'app').mkdir()
            (root / 'results.json').write_text('{"app": {}}')
            pairs = [[['a.cpp', 11], [name, offset]]
                     for name, offset in [('a.h', 9), ('b.h', 9), ('a.h', 10)]]
            (root / 'app' / 'differences.json').write_text(json.dumps({'extra': pairs}))
            (root / 'app.tsv').write_text(
                'a.cpp\t11\ta.h\t9\tautomatic\n' * 2 + 'a.cpp\t12\tb.h\t9\tconstruct\n')
            result = audit(root, root)
            self.assertEqual(result['counts'], {'automatic': 1, 'unconfirmed': 2})
            self.assertEqual(result['total'], 3)

from collections import Counter
import unittest

from dispatch_audit import classify, reconcile, references, residuals


class DispatchAuditTests(unittest.TestCase):
    def test_shared_headers_are_partitioned_by_tu(self):
        lines = ['tu\ta.cpp', 'kind\th.h\t9\tdependent', 'kind\th.h\t9\tdirect',
                 'tu\tb.cpp', 'kind\th.h\t9\tparameter', 'kind\th.h\t9\tvirtual']
        _, kinds = references(lines)
        self.assertEqual(classify(kinds['a.cpp', 'h.h', 9]), 'dependent')
        self.assertEqual(classify(kinds['b.cpp', 'h.h', 9]), 'ambiguous')
        self.assertEqual(classify(Counter(direct=1)), 'unmatched')
        for extra in ['tu\ta.cpp', 'kind\th.h\t1\tbad', 'kind\th.h\t-1\tdependent']:
            with self.assertRaises(ValueError):
                references(lines + [extra])

    def test_no_double_spending_nested_expression(self):
        # get().size() has one begin offset, two calls. Do not deduplicate
        # by location or let a third node consume the same evidence again.
        record = dict(tu='a.cpp', file='h.h', offset=9, length=4, resolved=False, kind='dependent')
        def check(ids, change=None):
            sites = [dict(record, node=i, reference=Counter(dependent=2)) for i in ids]
            records = [dict(record, node=i) for i in ids]
            if change:
                records[0].update(change)
            return reconcile(sites, records, dict(dispatch_counts=dict(
                dependent=dict(total=len(ids), unresolved=len(ids)))))
        self.assertEqual(check([1, 2])['dependent']['total'], 2)
        with self.assertRaises(ValueError):
            check([1, 2, 3])
        for change in [dict(tu='z'),dict(offset=8),dict(length=3),dict(kind='virtual'),dict(resolved=True),
                       dict(node=2),dict(resolved=0)]:
            with self.assertRaises(ValueError):
                check([1, 2], change)

    def test_reference_only_and_partial_inventory(self):
        _, kinds = references(['tu\ta.cpp', 'kind\th.h\t42\tvirtual',
                               'kind\th.h\t42\tvirtual', 'kind\th.h\t42\tdirect'])
        site = dict(tu='a.cpp', file='h.h', offset=42, engine_kind='virtual')
        self.assertEqual(residuals(kinds, [])[0]['count'], 2)
        self.assertEqual(residuals(kinds, [site])[0]['count'], 1)
        self.assertEqual(residuals(kinds, [site, site]), [])

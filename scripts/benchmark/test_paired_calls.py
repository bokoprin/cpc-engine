import unittest

from paired_calls import compare


class PairedCallsTests(unittest.TestCase):
    def test_missing_caller_is_not_a_negative(self):
        gold = [dict(id=1, answer=0, reason='absent')]
        pred = [dict(id=1, name='p', base=0, improved=0, joern=None,
                     explicit_cpc=0, explicit_joern=1)]
        result = compare(gold, pred)
        self.assertEqual(result['original']['common'], 0)
        self.assertEqual(result['original']['other']['tn'], 0)
        self.assertEqual(result['explicit']['other']['fp'], 1)
        self.assertIsNone(result['regression']['cpc']['f1'])
        for rows in ([], gold*2, [dict(gold[0], answer=True)], [dict(gold[0], reason='')],
                     [dict(gold[0], id=3)]):
            with self.assertRaises(ValueError):
                compare(rows, pred)

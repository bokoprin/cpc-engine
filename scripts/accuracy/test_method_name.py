import unittest
from score import method_name


class FixtureNames(unittest.TestCase):
    def test_match_only_exact_signature(self):
        row = [''] * 16
        row[3] = 'n::tag<2>::run:void (int)'
        row[15] = 'void (double)'
        self.assertEqual(method_name(row), row[3])
        row[15] = 'void (int)'
        self.assertEqual(method_name(row), 'n::tag<2>::run')

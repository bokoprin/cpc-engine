import unittest
from pathlib import Path

from observe_dispatch import definitions, identify_site


class DispatchObservations(unittest.TestCase):
    def test_multiple_calls_on_one_line(self):
        sites = {('source.cc', 4): {(10, 2), (30, 22)}}
        self.assertEqual(identify_site(sites, ('source.cc', 4, 22)), ('source.cc', 4, 30))
        self.assertIsNone(identify_site(sites, ('source.cc', 4, 0)))
        self.assertIsNone(identify_site(sites, ('source.cc', 4, 5)))
        sites['source.cc', 4].add((35, 22))
        self.assertIsNone(identify_site(sites, ('source.cc', 4, 22)))

    def test_repeated_instantiation_is_one_spelled_site(self):
        records = ('tu\tx.cc\nsite\th.h\t9\t3\t4\nsite\th.h\t9\t3\t4\n'
                   'symbol\th.h\t23\t5\tfirst\nsymbol\th.h\t42\t5\tsecond\n')
        db = [{'file': '/src/x.cc'}]
        symbols, sites = definitions(records, db, Path('/src'))
        self.assertEqual(identify_site(sites, ('h.h', 3, 0)), ('h.h', 3, 9))
        self.assertEqual(symbols['first', 'h.h'], {('h.h', 5, 23)})
        self.assertEqual(symbols['second', 'h.h'], {('h.h', 5, 42)})
        with self.assertRaises(ValueError):
            definitions(records + 'tu\tx.cc\n', db, Path('/src'))
        with self.assertRaises(ValueError):
            definitions('', db, Path('/src'))

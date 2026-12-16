import unittest
from unittest.mock import patch

from frontend_cases import definition, predict


class CaseTests(unittest.TestCase):
    source = '// 読み取り\nint run(){return 1;} int target(){return 0;}'
    case = dict(source=source, caller='int run()', dest='int target()', answer=0)

    def method(self, fragment):
        start = self.source.encode().index(fragment.encode())
        end = self.source.encode().index(b'}', start) + 1
        return [str(start), 'METHOD', '', '', '', '', 'src.cpp', '', '', str(start),
                str(end), '', '', 'false']

    def test_byte_offsets_and_unique_definitions(self):
        row = self.method('int run()')
        self.assertIs(definition({1: row}, self.source, 'int run()'), row)
        self.assertIsNone(definition({1: row, 2: row}, self.source, 'int run()'))
        with self.assertRaises(ValueError):
            definition({}, self.source, 'int ')

    def test_missing_target_is_not_a_true_negative(self):
        nodes = {1: self.method('int run()')}
        with patch('frontend_cases.graph', return_value=(nodes, [])):
            self.assertIsNone(predict(None, self.case))
            nodes[2] = self.method('int target()')
            self.assertEqual(predict(None, self.case), 0)

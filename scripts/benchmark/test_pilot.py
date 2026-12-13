import unittest

from pilot import score, summarize
from pilot_cases import CASES


class PilotTests(unittest.TestCase):
    def test_inventory(self):
        self.assertEqual(len(CASES), 4)
        for _, digest, _, observers, questions in CASES.values():
            self.assertEqual(len(digest), 64)
            self.assertEqual(len(questions), 5)
            self.assertEqual(len({q[0] for q in questions}), 5)
            self.assertEqual(len(set(observers)), len(observers))
            for _, defs, expected, reason in questions:
                self.assertTrue(defs and reason)
                self.assertEqual(len(set(expected)), len(expected))
                self.assertTrue(set(expected) <= set(observers))

    def test_counts_include_extra_candidates_on_empty_questions(self):
        result = summarize([dict(union=score({1, 2}, {1})),
                            dict(union=score(set(), {2, 3}))], "union")
        self.assertEqual((result["tp"], result["fp"], result["fn"]), (1, 2, 1))
        self.assertEqual(result["precision"], 1/3)
        self.assertEqual(result["recall"], .5)

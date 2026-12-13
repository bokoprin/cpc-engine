"""Tests for quality.counts: F1 aggregation with incomplete/invalid handling."""
import unittest

from quality import counts


def row(tp, fp, fn):
    return {"tp": tp, "fp": fp, "fn": fn}


class CountsTest(unittest.TestCase):
    def test_nine_perfect_plus_one_eighty_percent(self):
        rows = [row(5, 0, 0) for _ in range(9)] + [row(4, 1, 1)]
        result = counts(rows)
        self.assertAlmostEqual(result["macro"], (9 * 1.0 + 0.8) / 10)
        self.assertAlmostEqual(result["minimum"], 0.8)
        # micro: tp=49, fp=1, fn=1
        self.assertAlmostEqual(result["precision"], 49 / 50)
        self.assertAlmostEqual(result["recall"], 49 / 50)
        self.assertAlmostEqual(result["micro"], 98 / 100)
        self.assertEqual(result["fp"], 1)
        self.assertTrue(result["complete"])

    def test_fp_only_row_counts_with_f1_zero(self):
        rows = [row(3, 0, 0), row(0, 4, 0)]
        result = counts(rows)
        self.assertAlmostEqual(result["macro"], 0.5)
        self.assertEqual(result["minimum"], 0.0)
        self.assertEqual(result["fp"], 4)

    def test_empty_row_excluded_from_f1(self):
        rows = [row(2, 1, 0), row(0, 0, 0)]
        result = counts(rows)
        # empty row contributes nothing to F1
        self.assertAlmostEqual(result["macro"], 2 * 2 / (2 * 2 + 1 + 0))
        self.assertFalse(result["complete"])

    def test_all_empty_rows_incomplete(self):
        result = counts([row(0, 0, 0)])
        self.assertFalse(result["complete"])

    def test_missing_none_row_incomplete(self):
        result = counts([row(1, 0, 0), None])
        self.assertFalse(result["complete"])

    def test_all_none_rows_incomplete(self):
        result = counts([None, None])
        self.assertFalse(result["complete"])

    def test_negative_counts_raise(self):
        with self.assertRaises(ValueError):
            counts([row(-1, 0, 0)])
        with self.assertRaises(ValueError):
            counts([row(1, -2, 0)])
        with self.assertRaises(ValueError):
            counts([row(1, 0, -3)])

    def test_bool_counts_raise(self):
        with self.assertRaises(ValueError):
            counts([row(True, 0, 0)])
        with self.assertRaises(ValueError):
            counts([row(1, False, 0)])


if __name__ == "__main__":
    unittest.main()

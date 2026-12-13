import unittest

from gate import aggregate, status


def f1(tp, fp, fn):
    p = tp / (tp + fp) if tp + fp else 0.0
    r = tp / (tp + fn) if tp + fn else 0.0
    return 2 * p * r / (p + r) if p + r else 0.0


class TestAggregate(unittest.TestCase):
    def test_mixed_rows(self):
        rows = [{"tp": 3, "fp": 1, "fn": 0}, {"tp": 1, "fp": 0, "fn": 1}, None]
        out = aggregate(rows)
        self.assertEqual(out["total"], 3)
        self.assertEqual(out["valid"], 2)
        a, b = f1(3, 1, 0), f1(1, 0, 1)
        self.assertAlmostEqual(out["macro"], (a + b) / 2)
        self.assertAlmostEqual(out["micro"], f1(4, 1, 1))
        self.assertAlmostEqual(out["zero_fill"], (a + b + 0.0) / 3)
        self.assertAlmostEqual(out["minimum"], min(a, b))

    def test_zero_tp_fn_excluded_from_denominator(self):
        rows = [{"tp": 1, "fp": 0, "fn": 1}, {"tp": 0, "fp": 0, "fn": 0}]
        out = aggregate(rows)
        self.assertEqual(out["total"], 2)
        self.assertEqual(out["valid"], 1)
        v = f1(1, 0, 1)
        self.assertAlmostEqual(out["macro"], v)
        self.assertAlmostEqual(out["micro"], v)
        self.assertAlmostEqual(out["minimum"], v)
        self.assertAlmostEqual(out["zero_fill"], v / 2)

    def test_empty(self):
        out = aggregate([])
        self.assertEqual(out["total"], 0)
        self.assertEqual(out["valid"], 0)
        for key in ("macro", "micro", "minimum", "zero_fill"):
            self.assertIsNone(out[key])

    def test_all_none(self):
        out = aggregate([None, None])
        self.assertEqual(out["total"], 2)
        self.assertEqual(out["valid"], 0)
        for key in ("macro", "micro", "minimum"):
            self.assertIsNone(out[key])
        self.assertEqual(out["zero_fill"], 0.0)

    def test_invalid_raises(self):
        for bad in ({"tp": -1, "fp": 0, "fn": 0},
                    {"tp": 1, "fp": "x", "fn": 0},
                    {"tp": 1.5, "fp": 0, "fn": 0}):
            with self.assertRaises(ValueError):
                aggregate([bad])


class TestStatus(unittest.TestCase):
    def test_pass(self):
        self.assertEqual(status({"a": True, "b": True}), "PASS")

    def test_fail(self):
        self.assertEqual(status({"a": True, "b": False}), "FAIL")

    def test_fail_has_priority(self):
        self.assertEqual(status({"a": False, "b": None, "c": []}), "FAIL")

    def test_incomplete_none(self):
        self.assertEqual(status({"a": True, "b": None}), "INCOMPLETE")

    def test_incomplete_empty_value(self):
        self.assertEqual(status({"a": True, "b": []}), "INCOMPLETE")


if __name__ == "__main__":
    unittest.main()

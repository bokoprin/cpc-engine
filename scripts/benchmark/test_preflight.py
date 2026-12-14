import unittest
from unittest.mock import patch

import preflight


class PreflightTest(unittest.TestCase):
    def setUp(self):
        self.first = dict(name="alpha", repository="https://github.com/example/alpha.git",
                          revision="a" * 40, language="C", scope="library")
        self.next = dict(name="beta", repository="https://github.com/example/beta",
                         revision="b" * 40, language="C++", scope="library")
        self.pin = dict(commit="a" * 40, tus=2, lines=1000000,
                        dependencies={"count": 1, "sha256": "0" * 64})
        self.plan = {"alpha": dict(lang="C", pin=self.pin)}
        self.selected = preflight.inventory([self.first, self.next], [])

    def test_reject_reuse_and_swaps(self):
        for delta in (dict(name="ALPHA"), dict(repository=self.first["repository"]),
                      dict(scope=" "), dict(revision="a" * 40), dict(revision="HEAD")):
            with self.assertRaises(ValueError):
                preflight.inventory([self.first, {**self.next, **delta}], [])
        with self.assertRaises(ValueError):
            preflight.inventory([self.first], ["Alpha"])

    def test_pending_not_credited(self):
        with patch.object(preflight, "identify_row", return_value=self.pin):
            result = preflight.check(self.selected, self.plan)
        self.assertEqual(result["pending"], ["beta"])
        self.assertEqual(result["languages"], {"C": 1})
        self.assertEqual((result["verified"], result["over_100k"], result["over_1m"]), (1, 1, 1))

    def test_mismatch_or_unpinned_dependency(self):
        for delta in (dict(commit="c" * 40), dict(dependencies=None)):
            pin = {**self.pin, **delta}
            with patch.object(preflight, "identify_row", return_value=pin), self.assertRaises(ValueError):
                preflight.check(self.selected, {"alpha": dict(lang="C", pin=pin)})
        with patch.object(preflight, "identify_row", return_value=self.pin):
            for bad in ({"other": {}}, {}, {"alpha": dict(lang="C++", pin=self.pin)},
                        {"alpha": dict(lang="C", pin={})}):
                with self.assertRaises(ValueError):
                    preflight.check(self.selected, bad)

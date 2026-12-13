import unittest

from quality import evaluate


class DecisionTest(unittest.TestCase):
    def setUp(self):
        self.plan = [dict(name=str(i), lang="C" if i < 15 else "C++", pin=dict(tus=1, lines=1000000))
                     for i in range(30)]
        self.tp = dict(tp=100, fp=0, fn=0)
        record = dict(quality=dict(tus=1, clang_tus=1, fuzzy_tus=0, andersen_truncated=False,
                                   ifds_truncated=False, budget=dict(mode="precise", cutoffs=0, path_5_work=dict(visit_cap_skips=0))),
                      direct=self.tp, headers=self.tp)
        group = dict(valid=15, total=15, micro=1, macro=1, minimum=.95, macro_recall=1)
        groups = {k: group for k in ("C direct", "C++ direct", "C++ headers")}
        panel = dict(scale=dict(projects=30, over_100k=5, over_1m=2),
                     totals=dict(cutoffs=0, truncated_projects=0), groups=groups,
                     independent=True, projects={p["name"]: record.copy() for p in self.plan})
        self.report = dict(suite="commercial", status="PASS", release="PASS",
                           sections=dict(panel=panel, regression=dict(groups=groups, checks=dict(all=True)),
                                         holdout=dict(eligible=True, checks=dict(all=True))))
        self.e = dict(unsupported_explained=True, independent_review=True, no_silent_failures=True,
                      all_traces=True, no_total_miss=True, repeat=True, warm=True, reverse=True,
                      source_edit=True, header_edit=True, fixed_machine=True,
                      million=[dict(lines=1000000, seconds=1800, peak_bytes=32*1024**3)]*3)
        for key in ("callback", "virtual", "alias", "transfer", "branch", "impact"):
            self.e[key] = dict(projects={p["name"]: self.tp for p in self.plan},
                               sites=300, observed=.98, negative=100)
        self.e["impact"].update(questions=200, c=100, cpp=100, direct=40, indirect=40,
                                cross_file=40, conditional=40, empty=20, large=40,
                                audited=100, verified=98)

    def decision(self):
        return evaluate(self.report, self.plan, self.e)["status"]

    def test_boundary(self):
        self.assertEqual(self.decision(), "PASS")
        self.e["impact"]["verified"] = 97
        self.assertEqual(self.decision(), "FAIL")

    def test_minimum_and_missing(self):
        self.e = {}
        self.assertEqual(self.decision(), "INCOMPLETE")
        self.report["sections"]["panel"]["projects"]["23"]["direct"] = dict(tp=80, fp=20, fn=20)
        self.assertEqual(self.decision(), "FAIL")

    def test_uncertainty(self):
        self.e["transfer"]["projects"]["0"] = dict(tp=20, fp=80, fn=0)
        self.assertEqual(self.decision(), "INCOMPLETE")

    def test_uncertain_visits_block_release(self):
        record = self.report["sections"]["panel"]["projects"]["0"]
        record["quality"]["budget"]["path_5_work"]["visit_cap_skips"] = 1
        self.assertEqual(self.decision(), "INCOMPLETE")

    def test_empty(self):
        self.assertEqual(evaluate({}, [], {})["status"], "INCOMPLETE")

    def test_legacy_veto(self):
        self.report["release"] = "FAIL"
        self.assertEqual(self.decision(), "FAIL")

import unittest

from render import markdown


class ReportTest(unittest.TestCase):
    def test_commercial_leads_with_acceptance_not_regression(self):
        text = markdown(dict(suite="commercial", status="PASS", release="INCOMPLETE"))
        self.assertIn("**商用受入判定**　INCOMPLETE", text.splitlines()[2])
        self.assertIn("**開発回帰試験**　PASS", text)

    def test_query_counts_and_old_reports(self):
        work = dict(extended_queries=0, visit_cap_skips=11)
        quality = dict(budget=dict(cutoffs=0, path_5_work=work),
                       unresolved_indirect=0, indirect_sites=0)
        project = dict(quality=quality, direct=dict(f1=1), headers=dict(recall=1))
        report = dict(sections=dict(panel=dict(projects=dict(sample=project))))
        self.assertNotIn("省略があった探索", markdown(report))
        work.update(queries=12, visit_limited_queries=2, max_skips_per_query=7)
        text = markdown(report)
        self.assertIn("省略があった探索 2/12", text)
        self.assertIn("1探索あたり最大 7回", text)

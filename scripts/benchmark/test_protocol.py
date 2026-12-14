import json
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "accuracy"))
import gate
import holdout
import panel
import probes
import render
from inputs import TARGETS


class ProtocolTest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)

    def test_incomplete_coverage(self):
        plan = {"a":{"lang":"C"}, "b":{"lang":"C"}, "c":{"lang":"C++"}}
        perfect = dict(tp=10,fp=0,fn=0)
        result = {"a":{"direct":perfect}, "c":{"direct":perfect}}
        scored = gate.project_scores(plan,result)
        self.assertIsNone(scored["checks"]["C direct"])
        self.assertIsNone(scored["checks"]["C++ headers"])
        self.assertEqual(scored["groups"]["C direct"]["zero_fill"], .5)
        with self.assertRaises(ValueError):
            gate.project_scores(plan, {"unexpected":{}})

    def test_build_dependencies_pin_contents_and_paths(self):
        header = self.root / "generated.h"
        other = self.root / "system.h"
        header.write_text("#define LIMIT 1\n")
        other.write_bytes(header.read_bytes())
        paths = [str(header), str(other)]
        pin = panel.dependency_pin(paths)
        self.assertEqual(pin, panel.dependency_pin(paths[::-1]))
        self.assertNotEqual(panel.dependency_pin(paths[:1]), panel.dependency_pin(paths[1:]))
        header.write_text("#define LIMIT 2\n")
        self.assertNotEqual(pin, panel.dependency_pin(paths))
        header.unlink()
        for bad in (paths, [], paths[1:] * 2, ["system.h"], [str(self.root)]):
            with self.assertRaises(ValueError):
                panel.dependency_pin(bad)

    def test_missing_suite(self):
        with self.assertRaises(ValueError):
            gate.regression(dict(results={},status="PASS"), TARGETS)

    def test_reference_requires_unique_definition_and_tu_coverage(self):
        ref = self.root/"truth"
        base = "tu\ta.c\ndef\tutil.h\t5\t\tfn\ncall\tpart.c\t7\t\tfn\n"
        ref.write_text(base)
        src = {"a.c","part.c"}
        pairs,_ = panel.reference(ref,{"a.c"},src)
        self.assertEqual(pairs,{(("part.c",7),("util.h",5))})
        for tail in ["tu\ta.c\n","def\tutil.h\t6\t\tfn\n"]:
            ref.write_text(base+tail)
            with self.assertRaises(ValueError):
                panel.reference(ref,{"a.c"},src)

    def test_unused_definitions_only_in_supplementary_mode(self):
        ref = self.root/"truth"
        data = "tu\ta.c\ndef\tu.h\t5\t\tx\ndef\tu.h\t9\t\tx\n"
        ref.write_text(data)
        with self.assertRaises(ValueError):
            panel.reference(ref, {"a.c"}, {"a.c"})
        conflict = []
        calls, defs = panel.reference(ref, {"a.c"}, {"a.c"}, unused_conflicts=conflict)
        self.assertEqual((calls,defs), (set(), {("u.h",5),("u.h",9)}))
        self.assertEqual(len(conflict), 1)
        for source in ["a.c","u.h"]:
            ref.write_text(data+f"call\t{source}\t8\t\tx\n")
            with self.assertRaises(ValueError):
                panel.reference(ref, {"a.c"}, {"a.c"}, unused_conflicts=[])

    def test_duplicate_and_unsafe_names(self):
        path = self.root/"plan"
        for names in [["x","x"],["../escape"],[".."],[]]:
            path.write_text(json.dumps([dict(name=n,lang="C") for n in names]))
            with self.assertRaises(ValueError):
                panel.load_list(path)

    def test_incomplete_is_distinct_from_pass(self):
        report = dict(suite="smoke",status="PASS",sections={})
        self.assertEqual(gate.status(gate.release_checks(report)), "INCOMPLETE")
        report.update(suite="commercial",status="FAIL")
        self.assertEqual(gate.status(gate.release_checks(report)), "FAIL")

    def test_diagnostic_duplicates_and_missing_labels(self):
        pair = dict(rule="CWE-369-DIV-ZERO", line=1, positive="a", negative="b",
                    positive_renamed="c", negative_renamed="d")
        self.assertEqual(len(holdout.validate({"pairs":[pair]})),2)
        for rows in ([],[pair,pair],[dict(pair,line=None)],[dict(pair,line=2)],
                     [dict(pair,positive_renamed="a")]):
            with self.assertRaises(ValueError):
                holdout.validate({"pairs":rows})

    def test_invalid_telemetry(self):
        passes = {str(i):{"cutoffs":0} for i in range(9)}
        budget = dict(mode="precise",factor=4,cutoffs=0,passes=passes)
        data = dict(schema=1,tus=1,clang_tus=1,fuzzy_tus=0,indirect_sites=0,
                    unresolved_indirect=0,budget=budget)
        path = self.root/"analysis-quality.json"
        for change in (dict(fuzzy_tus=1),dict(unresolved_indirect=1),
                       dict(budget=dict(budget,cutoffs=1)),dict(tus=2)):
            path.write_text(json.dumps(dict(data,**change)))
            with self.assertRaises(ValueError):
                probes.inspect(self.root,1,"precise")

    def test_markdown_missing_data(self):
        text = render.markdown({"checks":{"a|b":None}})
        self.assertIn("INCOMPLETE",text)
        self.assertIn(r"a\|b",text)

    def test_largest_project_cannot_hide_behind_macro(self):
        group = {"micro":.9, "macro":.999, "total":10, "valid":10}
        report = dict(suite="commercial", status="PASS", sections={
            "panel":{"groups":{"C++ direct":group}}})
        self.assertFalse(gate.release_checks(report)["C++ micro F1"])

    def test_panel_truncation_blocks_release(self):
        report = dict(suite="commercial", status="PASS", sections={"panel":{
            "totals":{"cutoffs":1, "truncated_projects":0}}})
        self.assertEqual(gate.status(gate.release_checks(report)), "FAIL")

    def test_release_requires_all_evidence(self):
        group = dict(micro=1, macro=1,total=15,valid=15)
        report = dict(suite="commercial",status="PASS",sections={
            "holdout":{"eligible":True},
            "panel":{"totals":{"cutoffs":0,"truncated_projects":0},
                     "scale":{"projects":30,"over_100k":5,"over_1m":2},
                     "independent":True,
                     "groups":{"C direct":group,"C++ direct":group}}})
        self.assertEqual(gate.status(gate.release_checks(report)), "PASS")
        report["sections"]["panel"]["independent"] = False
        self.assertEqual(gate.status(gate.release_checks(report)), "INCOMPLETE")

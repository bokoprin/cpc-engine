import tempfile
import unittest
from pathlib import Path

import corpus
import diagnostics
import inputs
import score


class AccuracyTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)

    def test_require_complete_clang(self):
        def line(ok, total, fallback):
            return (
                f"[Frontend] Hybrid Clang+CFG: {ok}/{total} TUs via Clang "
                f"(clang::CFG::buildCFG), {fallback}/{total} fallback to Fuzzy\n"
            )

        score.check_frontend(line(10, 10, 0), 10)
        for log in [
            "",
            line(0, 2, 2),
            line(1, 2, 1),
            line(2, 2, 0) * 2,
            line(1, 1, 0),
            line(2, 2, 0) + "fatal error: header not found",
        ]:
            with self.subTest(log=log), self.assertRaises(ValueError):
                score.check_frontend(log, 2)

    def test_unscorable(self):
        self.assertIsNone(score.metric(set(), set())["f1"])
        self.assertIsNone(score.metric(set(), {1})["recall"])
        self.assertIsNone(score.metric({1}, set())["precision"])
        self.assertEqual(score.metric({1}, set())["f1"], 0)

    def test_same_usr_distinct_translation_units(self):
        ref = self.root / "graph.ref"
        rows = ["tu\tone.c", "tu\ttwo.c"]
        for src, folder in [("one.c", "a"), ("two.c", "b")]:
            rows += [f"def\t{folder}/common.h\t0\t{src}\tX", f"call\t{src}\t7\t{src}\tX"]
        ref.write_text("\n".join(rows))
        calls, _ = score.reference(ref, {"one.c", "two.c"})
        self.assertEqual(
            calls, {(("one.c", 7), ("a/common.h", 0)), (("two.c", 7), ("b/common.h", 0))}
        )
        with self.assertRaisesRegex(ValueError, "coverage"):
            score.reference(ref, {"one.c", "two.c", "three.c"})
        ref.write_text(ref.read_text() + "\ndef\tb/common.h\t0\tone.c\tX\n")
        with self.assertRaisesRegex(ValueError, "conflicting"):
            score.reference(ref, {"one.c", "two.c"})

    def test_first_row_and_duplicate_edges(self):
        root = self.root
        file = root / "main.c"
        file.touch()
        inputs.database(root, [file], ["clang"])
        ref = root / "sample.ref"
        ref.write_text("tu\tmain.c\ndef\ta/common.h\t1\t\tF\ncall\tmain.c\t2\t\tF\n")
        graph = root / "neo4j"
        graph.mkdir()
        (graph / "nodes_data.csv").write_text(
            "0,CALL,f,f,f,int,main.c,1,1,2,3,1,-1,false,STATIC_DISPATCH\n"
            "1,METHOD,f,f,f,int,a/common.h,1,1,1,7,1,-1,false,STATIC_DISPATCH\n"
            "2,METHOD,f,f,f,int,b/common.h,1,1,1,7,1,-1,false,STATIC_DISPATCH\n"
        )
        (graph / "edges_data.csv").write_text("0,1,CALL\n0,2,CALL\n0,2,CALL\n")
        result = score.score(root, root, ref)
        self.assertEqual(result["direct"]["tp"], 1)
        self.assertEqual(result["direct"]["fp"], 1)
        self.assertEqual(result["duplicates"], 1)

    def test_oracle_error_is_fatal(self):
        with self.assertRaisesRegex(ValueError, "exit=1"):
            score.run_logged(["/bin/false"], self.root / "oracle.log")

    def test_renames_are_real(self):
        with self.assertRaises(ValueError):
            diagnostics.rename_identifiers("int untouched;")
        self.assertEqual(len(diagnostics.cases), 90)
        for _, _, bad, _, safe, _ in diagnostics.cases:
            for code in (bad, safe):
                self.assertNotEqual(code, diagnostics.rename_identifiers(code))

    def test_incomplete_is_never_a_pass(self):
        targets = [t for t in inputs.TARGETS if t["suite"] == "oss"]
        self.assertEqual(len(set(t["name"] for t in targets)), 20)
        good = dict(direct=dict(f1=1), headers=dict(recall=1), dispatch=[dict(captured=True)] * 13)
        rows = {t["name"]: good for t in targets}
        self.assertTrue(corpus.oss_summary(targets, rows)["C++"]["passed"])
        rows["fmt"] = dict(error="incomplete")
        group = corpus.oss_summary(targets, rows)["C++"]
        self.assertFalse(group["passed"])
        self.assertIsNone(group["direct_f1"])
        self.assertEqual(group["direct_f1_zero_for_incomplete"], 0.9)

    def test_offline_digest_check(self):
        target = inputs.TARGETS[0]
        (self.root / (target["name"] + ".tar.gz")).write_bytes(b"wrong")
        with self.assertRaisesRegex(ValueError, "digest mismatch"):
            inputs.fetch(target, self.root, True)

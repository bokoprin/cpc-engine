import csv
from pathlib import Path
import tempfile
import unittest

from scale import generate, write
from scale_score import bind, expected, in_budget, projection


class ScaleTests(unittest.TestCase):
    def test_boundaries(self):
        run = dict(lines=1_000_000, seconds=1800, peak_bytes=32*1024**3)
        self.assertTrue(in_budget(run))
        for key, bad in (("lines",999999),("seconds",1801),("seconds",float("nan")),
                         ("peak_bytes",0),("peak_bytes",32*1024**3+1),("seconds",True)):
            self.assertFalse(in_budget({**run,key:bad}))

    def test_expected_offsets_follow_edit(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)/"src"
            generate(root, 2)
            before = expected(root,2,False,False)
            self.assertEqual(len(before),400)
            for a,off,b,target,name in before:
                self.assertTrue((root/a).read_bytes()[off:].startswith((b"MIX(", b"right(")))
                self.assertTrue((root/b).read_bytes()[target:].startswith(("unsigned "+name).encode()))
            edited = root/"unit001.c"
            edited.write_text(edited.read_text().replace("return right(x);","return left(x);",1))
            self.assertEqual(expected(root,2,False,False),before)
            after = expected(root,2,True,False)
            self.assertNotEqual(after,before)
            self.assertEqual(len(after - expected(root,2,True,True)),200)

    def test_projection_ignores_ids_not_targets_or_multiplicity(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root/"neo4j").mkdir()
            write(root/"findings.sarif", {"runs":[{"results":[]}]})
            def sample(a,b,offset,repeat,ty="int",src=None):
                with (root/"neo4j/nodes_data.csv").open("w",newline="") as f:
                    out = csv.writer(f)
                    for i, kind, pos in [(a,"CALL",7),(b,"METHOD",offset)]:
                        out.writerow([i,kind,"","foo","",ty,"a.c",1,1,pos,24,0,0,"false"])
                (root/"neo4j/edges_data.csv").write_text(f"{a},{b},CALL\n"*repeat)
                return projection(root,src)[2]
            def lambda_type(name, column):
                src = root/name
                return sample(1,2,20,1,f"(lambda at {src}/a.cpp:7:{column})",src)

            self.assertEqual(lambda_type("one",2),lambda_type("two",2))
            self.assertNotEqual(lambda_type("one",2),lambda_type("two",4))
            baseline = sample(1,2,20,1)
            self.assertEqual(baseline,sample(5,3,20,1))
            self.assertNotEqual(baseline,sample(5,3,21,1))
            self.assertNotEqual(baseline,sample(5,3,20,2))

    def test_bind_requires_matching_binary_and_consistency(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            pin = {"cli":"v1", "extractor":"e1"}
            write(root/"input.json", {"machine":pin})
            write(root/"summary.json", {"binaries":pin})
            write(root/"score.json", {"consistent":False})
            with self.assertRaises(ValueError):
                bind(root, root/"summary.json")
            write(root/"summary.json", {"binaries":dict(pin, cli="v2")})
            write(root/"score.json", {"consistent":True,"checks":{}, "million":[]})
            with self.assertRaises(ValueError):
                bind(root, root/"summary.json")

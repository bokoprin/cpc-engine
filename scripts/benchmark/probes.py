"""Closed-world structural and timing probes. Only bundled toy programs execute."""
import csv
import hashlib
import json
from pathlib import Path
import re
import shutil
import statistics
import subprocess
import time

from inputs import database
from score import check_frontend, graph, metric, targets, units, write

HERE = Path(__file__).resolve().parent


def read(path):
    return json.loads(path.read_text())


def inspect(out, tus, mode):
    q = read(out / "analysis-quality.json")
    b = q["budget"]
    if (q["schema"] != 1 or q["clang_tus"] != tus or q["tus"] != tus or q["fuzzy_tus"]
            or b["mode"] != mode or b["factor"] != {"fast": 1, "precise": 4, "exhaustive": 16}[mode]
            or len(b["passes"]) != 9 or sum(v["cutoffs"] for v in b["passes"].values()) != b["cutoffs"]
            or not 0 <= q["unresolved_indirect"] <= q["indirect_sites"]):
        raise ValueError("analysis telemetry mismatch")
    return q


def analyze(opts, root, out, mode="precise", cache=None, points=False):
    out.mkdir(parents=True)
    cmd = [opts.cli, root, "--compile-commands", root/"compile_commands.json",
           "--out", out, "--extractor", opts.extractor, "--profile", "misra", "--accuracy", mode]
    if cache:
        cmd.extend(["--cache", cache])
    if points:
        cmd.append("--emit-points-to")
    start = time.perf_counter()
    with (out / "cli.log").open("w") as stream:
        subprocess.run(cmd, stdout=stream, stderr=subprocess.STDOUT, timeout=opts.timeout, check=True)
    elapsed = time.perf_counter() - start
    count = len(units(root))
    check_frontend((out/"cli.log").read_text(), count)
    return dict(inspect(out, count, mode), wall=elapsed)


def fixture(dest, name):
    root = dest / "src"
    root.mkdir(parents=True)
    file = root / name
    shutil.copyfile(HERE / name, file)
    flags = ["clang++", "-std=c++17"] if file.suffix == ".cpp" else ["clang", "-std=c11"]
    database(root, [file], flags)
    return root, file


def dispatch(opts, dest, virtual=True):
    root, file = fixture(dest, "dispatch.cpp" if virtual else "callback.c")
    exe = dest / "observe"
    kind = "virtual" if virtual else "callback"
    flags = ["clang++", "-std=c++17"] if virtual else ["clang", "-std=c11"]
    subprocess.run([*flags, "-O0", file, "-o", exe], check=True, timeout=30)
    rows = subprocess.check_output([exe], text=True, timeout=10).splitlines()
    labels = {}
    for i, line in enumerate(file.read_text().splitlines(), 1):
        match = re.search(r"// target (\d+)$", line)
        if match:
            labels[int(match[1])] = i
    expected = {(int(line), file.name, labels[int(key)]) for line, key in map(str.split, rows)}
    size = 10 if virtual else 3
    if len(labels) != (3 if virtual else 2) or len({x[0] for x in expected}) != size or len(rows) != size:
        raise ValueError("dynamic oracle coverage")
    out = dest / "graph"
    quality = analyze(opts, root, out)
    edges = graph(out)[1]
    actual = {(line, n[6], int(n[7])) for line, _, _ in expected
              for n in targets(edges, file.name, line)}
    m = metric(expected, actual)
    return dict(quality=quality, dispatch=m, missing=sorted(expected-actual), extra=sorted(actual-expected),
                checks={kind+" recall": (m["recall"] or 0) >= .98,
                        kind+" precision": (m["precision"] or 0) >= .95})


def edge_lines(folder):
    def rows(table):
        with (folder/"neo4j"/(table+"_data.csv")).open(newline="") as f:
            yield from csv.reader(f)
    nodes = {r[0]: int(r[7]) for r in rows("nodes")}
    return {(nodes[a], nodes[b], k) for a, b, k in rows("edges")}


def flow(opts, dest):
    root, _ = fixture(dest, "flow.c")
    out = dest / "graph"
    quality = analyze(opts, root, out, points=True)
    edges = edge_lines(out)
    points = read(out/"points-to.json")
    # Only explicitly labelled decisions enter the denominator.
    gold = {
        "CALL": ({(12,1),(14,1)}, {(12,5),(14,5)}),
        "CDG": ({(11,12),(11,14)}, {(11,16),(11,8)}),
        "CFG": ({(11,12),(11,14),(12,16),(14,16)}, {(12,14),(14,12),(11,16)}),
        "REACHING_DEF": ({(5,12),(5,14),(12,1),(14,1),(8,9)}, {(6,1),(7,1),(9,14),(10,12)}),
    }
    results = {}
    for kind, (yes, no) in gold.items():
        observed = {(a,b) for a,b,k in edges if k == kind}
        results[kind] = metric(yes, (yes | no) & observed)
    expected = {("run::p","run::out"), ("run::q","run::out"), ("run::r","run::other")}
    actual = {(p,obj) for p,objs in points.items() for obj in objs if p in {a for a,_ in expected}}
    results["points-to"] = metric(expected, actual)
    alias = {(p,q) for p in points for q in points if p < q and set(points[p]) & set(points[q])}
    results["alias"] = metric({("run::p","run::q")}, alias)
    return dict(quality=quality, metrics=results, points=points,
                checks={k: v["f1"] == 1 for k,v in results.items()})


def signature(folder):
    _, edges = graph(folder)
    def loc(r):
        return r[6], r[9], r[3]
    calls = sorted((loc(a), loc(b), k) for a,b,k in edges)
    rules = []
    for row in read(folder/"findings.sarif")["runs"][0]["results"]:
        obj = row["locations"][0]["physicalLocation"]
        rules.append((row["ruleId"], obj["artifactLocation"]["uri"],
                      obj["region"]["startLine"], obj["region"].get("startColumn", 0),
                      row["properties"]["confidence"]))
    return hashlib.sha256(json.dumps([calls, sorted(rules)]).encode()).hexdigest()


def compare(opts, dest, root):
    modes = ["fast","precise","exhaustive"]
    rows = []
    count = len(units(root))
    for i in range(opts.repeat):
        for warm in (False, True):
            order = modes[i%3:] + modes[:i%3]
            for mode in reversed(order) if warm else order:
                pair = dest / str(i) / mode
                out = pair / ("warm" if warm else "cold")
                q = analyze(opts, root, out, mode, pair/"cache")
                if (q["cache_hits"], q["cache_misses"]) != ((count,0) if warm else (0,count)):
                    raise ValueError("unexpected cache state")
                rows.append(dict(mode=mode, warm=warm, run=i, signature=signature(out), **q))
                write(dest/"measurements.json", rows)
    checks = {}
    timing = {}
    for mode in modes:
        subset = [r for r in rows if r["mode"] == mode]
        checks[mode+" repeatability"] = len({r["signature"] for r in subset}) == 1
        timing[mode] = {state: statistics.median(
            r["wall"] for r in subset if r["warm"] == (state=="warm")) for state in ("cold","warm")}
    return dict(checks=checks, median_seconds=timing, runs=len(rows),
                distinct_outputs=len({r["signature"] for r in rows}),
                cutoffs={r["mode"]:r["budget"]["cutoffs"] for r in rows if not r["warm"]})

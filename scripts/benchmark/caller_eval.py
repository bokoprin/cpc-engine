"""Independent observer scopes for source-level caller queries, development only."""
import argparse
import csv
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"accuracy"))
from inputs import database
from score import check_frontend, graph, units, write
from pilot import score, sha, summarize
from pilot_cases import CASES, SNAPPY_CC

# Input scope from the four two-step questions in the original pilot.
TWO = {"parse_hex4", "cJSON_ParseWithLengthOpts", "remove_comments", "snappy::MaxCompressedLength"}


def collect(opts, root, folder, symbols, depth):
    folder.mkdir(parents=True)
    cmd = [opts.cli, root, "--out", folder, "--extractor", opts.extractor,
           "--accuracy", "precise", "--profile", "misra", "--impact-depth", str(depth)]
    for symbol in symbols:
        cmd.extend(["--impact", symbol])
    log = folder/"cli.log"
    with log.open("w") as stream:
        subprocess.run(cmd, stdout=stream, stderr=subprocess.STDOUT, check=True, timeout=opts.timeout,
                       env=dict(os.environ, CPG_STRICT_CLANG="1"))
    check_frontend(log.read_text(), len(units(root)))
    meta = json.loads((folder/"analysis-quality.json").read_text())
    if meta["budget"]["cutoffs"] or meta["andersen_truncated"] or meta["ifds_truncated"]:
        raise ValueError("truncated analysis")
    data = json.loads((folder/"impact.json").read_text())
    if data["max_depth"] != depth or [q["symbol"] for q in data["queries"]] != symbols:
        raise ValueError("query inventory mismatch")
    nodes, links = graph(folder)
    edges = {(int(a[0]), int(b[0]), k) for a,b,k in links}
    with (folder/"neo4j/edges_data.csv").open(newline="") as f:
        owners = {(int(a), int(b)) for a,b,k in csv.reader(f) if k == "CONTAINS"}
    for query in data["queries"]:
        roots = {n["id"] for n in query["definitions"]}
        for item in query["candidates"]:
            path = item["path"]
            if not 1 <= len(path) == item["distance"] <= depth:
                raise ValueError("path length")
            prev = path[0]["from"]["id"]
            if prev not in roots:
                raise ValueError("unrelated root")
            for step in path:
                site = step["site"]
                kind = {"direct": "CALL", "indirect": "INDIRECT_CALL"}[step["kind"]]
                if step["from"]["id"] != prev or (site["id"], prev, kind) not in edges:
                    raise ValueError("broken call witness")
                if (step["to"]["id"], site["id"]) not in owners:
                    raise ValueError(("wrong caller",step))
                for loc in (site, step["from"], step["to"]):
                    row = nodes[str(loc["id"])]
                    if (loc["file"],loc["line"]) != (row[6],int(row[7])):
                        raise ValueError(("location drift",loc,row[6:8]))
                prev = step["to"]["id"]
            if prev != item["caller"]["id"]:
                raise ValueError("caller mismatch")
    return data["queries"]


def pilot(opts):
    rows = []
    for name, (file, digest, origin, scope, questions) in CASES.items():
        root = opts.regression/name/"src"
        if sha(root/file) != digest or (origin != file and sha(root/origin) != SNAPPY_CC):
            raise ValueError("pilot source drift")
        queries = collect(opts, root, opts.out/name, [q[0] for q in questions], 2)
        for (symbol, defs, expected, reason), query in zip(questions, queries, strict=True):
            actual = sorted(d["line"] for d in query["definitions"] if d["file"] == origin)
            if actual != defs:
                raise ValueError(("seed mismatch",symbol,actual))
            depth = 2 if symbol in TWO else 1
            found = {c["caller"]["line"] for c in query["candidates"] if c["distance"] <= depth
                     and c["caller"]["file"] == file and c["caller"]["line"] in scope}
            rows.append(dict(project=name, symbol=symbol, depth=depth, expected=expected, reason=reason,
                             found=sorted(found), missed=sorted(set(expected)-found),
                             extra=sorted(found-set(expected)), counts=score(set(expected),found)))
    return dict(independent=False, cases=sha(Path(__file__).with_name("pilot_cases.py")),
                exact=sum(not r["missed"] and not r["extra"] for r in rows),
                metrics=summarize(rows,"counts"), questions=rows)


def fixture(opts):
    root = opts.out/"fixture-src"
    root.mkdir()
    f = root/"impact_fixture.cpp"
    shutil.copyfile(Path(__file__).with_name(f.name), f)
    database(root, [f], ["clang++","-std=c++17"])
    exe = opts.out/"check"
    subprocess.run(["clang++","-std=c++17", f, "-o", exe], check=True, timeout=30)
    subprocess.run([exe], check=True, timeout=10)
    expected = {
        "leafNodeValue": {"middleChainNode": 1, "rootChainEntry": 2},
        "middleChainNode": {"rootChainEntry": 1, "positiveSelfCheck": 2, "negativeSelfCheck": 2},
        "unrelatedSiblingNode": {"negativeSelfCheck": 1, "main": 2},
        "recursiveAccumulate": {"recursiveDriver": 1, "positiveSelfCheck": 2},
        "callbackTarget": {"runCallback": 1, "positiveSelfCheck": 2},
        "VirtualAlpha::value": {"overrideProbe": 1, "positiveSelfCheck": 2},
        "VirtualBeta::value": {"overrideProbe": 1, "positiveSelfCheck": 2},
        "Left::convert": {"leftOnly": 1, "main": 2},
        "Right::convert": {"rightOnly": 1, "main": 2},
        "Square::sides": {"heapShape": 1, "borrowedShape": 1},
        "Triangle::sides": {"temporaryShape": 1, "borrowedShape": 1},
        "silentLeaf": {}, "absent": {},
    }
    for depth in (1,2):
        results = collect(opts, root, opts.out/f"fixture-{depth}", list(expected), depth)
        for q in results:
            key = q["symbol"]
            actual = {c["caller"]["symbol"]: c["distance"] for c in q["candidates"]}
            indirect = key in {"callbackTarget", "VirtualAlpha::value", "VirtualBeta::value", "Square::sides", "Triangle::sides"}
            for item in q["candidates"]:
                first = item["path"][0]
                count = 2 if first["to"]["symbol"] == "borrowedShape" else 1
                if (first["kind"] == "indirect") != indirect or first["target_count"] != count:
                    raise ValueError(("dispatch mismatch",key,first))
            target = {k:v for k,v in expected[key].items() if v <= depth}
            if actual != target or (q["status"] == "not_found") != (key == "absent"):
                raise ValueError((key, actual, target, q["status"]))
    return 2*len(expected)


def transfer(opts):
    """Labelled graph facts. Runtime checks do not certify static value flow."""
    from probes import analyze, edge_lines, fixture as prepare, read
    root, file = prepare(opts.out/"transfer", "transfer.cpp")
    exe = opts.out/"branches"
    subprocess.run(["clang++", "-std=c++17", file, "-o", exe], check=True, timeout=30)
    subprocess.run([exe], check=True, timeout=10)
    out = opts.out/"transfer"/"graph"
    quality = analyze(opts, root, out, points=True)
    if quality["budget"]["cutoffs"] or quality["andersen_truncated"] or quality["ifds_truncated"]:
        raise ValueError("truncated transfer graph")
    edges = edge_lines(out)
    labels = {
        "CALL": ({(15,1),(17,4)}, {(15,4),(17,1)}),
        "REACHING_DEF": ({(10,11),(11,12),(12,15),(13,17),(15,1),(17,4)},
                         {(12,17),(13,15),(15,4),(17,1)}),
        "CDG": ({(14,15),(14,17)}, {(14,19),(14,13)}),
        "CFG": ({(14,15),(14,17),(15,19),(17,19)}, {(15,17),(17,15),(14,19)}),
    }
    result = {}
    for kind, (yes, no) in labels.items():
        actual = {(a,b) for a,b,k in edges if k == kind}
        if yes - actual or no & actual:
            raise ValueError((kind, yes - actual, no & actual))
        result[kind] = dict(tp=len(yes), tn=len(no), fp=0, fn=0)
    points = read(out/"points-to.json")
    names = ["p","q","copy","other"]
    for key in names:
        expected = "second" if key == "other" else "first"
        if points["selectValue::"+key] != ["selectValue::"+expected]:
            raise ValueError(("points-to",key,points))
    pairs = {(a,b) for i,a in enumerate(names) for b in names[i+1:]}
    aliases = {(a,b) for a,b in pairs if set(points["selectValue::"+a]) & set(points["selectValue::"+b])}
    if aliases != {("p","q"),("p","copy"),("q","copy")}:
        raise ValueError(("alias",aliases))
    result["alias"] = dict(tp=len(aliases), tn=len(pairs-aliases), fp=0, fn=0)
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    for param in ("cli","extractor","out","regression"):
        parser.add_argument("--"+param, type=lambda p: Path(p).resolve(), required=param!="regression")
    parser.add_argument("--timeout", type=int, default=180)
    opts = parser.parse_args()
    opts.out.mkdir(parents=True)
    result = pilot(opts) if opts.regression else {}
    result["fixture_checks"] = fixture(opts)
    result["transfer"] = transfer(opts)
    write(opts.out/"results.json", result)
    print(result.get("metrics"), result["fixture_checks"])

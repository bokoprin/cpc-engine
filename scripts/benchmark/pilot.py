"""Score both depth-eight impact slices against predeclared source observers."""
import argparse
import csv
import hashlib
import json
from pathlib import Path
import subprocess

from pilot_cases import CASES, SNAPPY_CC
from quality import counts


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def score(expected, actual):
    return dict(tp=len(actual & expected), fp=len(actual - expected), fn=len(expected - actual))


def project(root, probe, spec):
    file, digest, origin, observers, questions = spec
    folder = root/"graph"
    if sha(root/"src"/file) != digest or (origin != file and sha(root/"src"/origin) != SNAPPY_CC):
        raise ValueError(f"source drift: {file}")
    meta = json.loads((folder/"analysis-quality.json").read_bytes())
    if (meta["budget"]["mode"] != "precise" or meta["tus"] != meta["clang_tus"]
            or meta["budget"]["cutoffs"] or meta["andersen_truncated"] or meta["ifds_truncated"]):
        raise ValueError("incomplete analysis")
    slab = folder/"graph.cpgslab"
    nodes = folder/"neo4j/nodes_data.csv"
    edges = folder/"neo4j/edges_data.csv"
    with nodes.open(newline="") as stream:
        rows = {int(r[0]): r for r in csv.reader(stream)}
    methods = {i: r for i, r in rows.items() if r[1] == "METHOD" and r[13] == "false"}
    scope = {i: int(r[7]) for i, r in methods.items() if r[6] == file and int(r[7]) in observers}
    if sorted(scope.values()) != sorted(observers):
        raise ValueError("ambiguous or missing observer")
    labels = {line: methods[i][3] for i, line in scope.items()}
    owners = {i: {line} for i, line in scope.items()}
    with edges.open(newline="") as stream:
        for a, b, kind in csv.reader(stream):
            if kind == "CONTAINS" and int(a) in scope:
                owners.setdefault(int(b), set()).add(scope[int(a)])
    raw = subprocess.check_output([probe, slab, *(q[0] for q in questions)], text=True, timeout=120)
    results = []
    for line, (symbol, defs, targets, reason) in zip(raw.splitlines(), questions, strict=True):
        row = json.loads(line)
        actual_defs = sorted(int(r[7]) for r in methods.values() if r[6] == origin and r[3] == symbol)
        if (actual_defs != defs or row["symbol"] != symbol or not set(targets) <= set(observers)
                or not set(row["forward"] + row["backward"]) <= rows.keys()):
            raise ValueError("definition or label drift: "+symbol)
        expected = set(targets)
        def view(ids):
            evidence = {}
            for node in sorted(ids):
                for n in owners.get(node, ()):
                    if labels[n] != symbol:
                        evidence.setdefault(n, []).append([node, rows[node][1], int(rows[node][7])])
            return evidence
        fwd, rev = view(row["forward"]), view(row["backward"])
        found = set(fwd) | set(rev)
        results.append(dict(symbol=symbol, seeds=row["seeds"], definition=defs, reason=reason,
                            expected=targets, forward=fwd, backward=rev, found=sorted(found),
                            missed=sorted(expected-found), extra=sorted(found-expected),
                            union=score(expected, found), forward_only=score(expected, set(fwd)),
                            backward_only=score(expected, set(rev))))
    return dict(file=file, definition_file=origin, observers=labels, questions=results,
                hashes={p.name: sha(p) for p in (slab, nodes, edges, root/"src"/file, root/"src"/origin)})


def summarize(rows, key):
    totals = {k: sum(r[key][k] for r in rows) for k in ("tp", "fp", "fn")}
    return counts([totals])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("regression", type=Path)
    parser.add_argument("probe", type=Path)
    args = parser.parse_args()
    projects = {name: project(args.regression/name, args.probe.resolve(), spec)
                for name, spec in CASES.items()}
    rows = [q for p in projects.values() for q in p["questions"]]
    metrics = {k: summarize(rows, k) for k in ("union", "forward_only", "backward_only")}
    metrics["projects"] = counts([summarize(p["questions"], "union") for p in projects.values()])
    print(json.dumps(dict(independent=False, probe=sha(args.probe), cases=sha(Path(__file__).with_name("pilot_cases.py")),
                          total=len(rows), exact=sum(not r["missed"] and not r["extra"] for r in rows),
                          total_miss=sum(bool(r["expected"]) and not r["found"] for r in rows),
                          metrics=metrics, projects=projects), indent=2, ensure_ascii=False))


if __name__ == "__main__":
    main()
